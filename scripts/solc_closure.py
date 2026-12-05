"""A frozen import closure as one SourceUnit, for solc_ast_to_lean_source.py --closure DIR.

DIR holds closure.json ({"entry", "sources": [{"path", "sha256"}], "remappings": [{"context",
"prefix", "path"}], "source_closure_sha256"}) and closure/, a copy of exactly those files, as
solar-certify writes them; the driver checks DIR against the compile's stage manifest. This
module parses closure.json into typed records (Closure, Source, Remapping; a field missing, extra
or of another type is refused), checks each file's SHA-256 again, gives solc every source by
content (so it reads nothing from disk), and joins the closure into one SourceUnit: every unit's
declarations, imported units first, with the import directives dropped.

The join has the meaning of the closure exactly when every name resolves to the same declaration
in both. It is refused otherwise, conservatively:
- an import with an alias (import "x" as X, import * as X from "x", import {A as B} from "x"),
  whose names exist only in the importer;
- two top-level declarations of the closure with one name (two contracts, two free functions,
  overloads across files included, a struct and an enum...), which the join would make one scope;
- a file-level using-for directive that is not global, which applies to its own file only;
- a pragma other than `pragma solidity` (`abicoder`, `experimental`) that not every unit has
  alike: it applies to its own file only, and the join would apply it to every file;
- a source the closure lists twice, or that does not match its SHA-256.
The digest (source_closure_sha256) is the run's; it is written into the generated module beside
the entry's name, and this module does not recompute it.

The solc AST nodes the join reads (import directives, top-level declarations, solc's per-source
output) are parsed into typed records too; the joined SourceUnit stays the AST dictionary the
frontend translates.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, fields
from pathlib import Path
from typing import Any, Callable

Fail = Callable[[str], Any]

TOP_LEVEL_DECLARATIONS = {
    "ContractDefinition",
    "FunctionDefinition",
    "VariableDeclaration",
    "EventDefinition",
    "ErrorDefinition",
    "StructDefinition",
    "EnumDefinition",
    "UserDefinedValueTypeDefinition",
}

SHA256 = re.compile(r"[0-9a-f]{64}")


def _record(cls, raw: Any, what: str, fail: Fail):
    """RAW as a CLS whose fields are all strings: exactly its fields, each a string."""
    names = [f.name for f in fields(cls)]
    if not isinstance(raw, dict) or sorted(raw) != sorted(names):
        fail(f"--closure: {what} must have exactly the fields {sorted(names)}")
    if not all(isinstance(raw[n], str) for n in names):
        fail(f"--closure: every field of {what} must be a string")
    return cls(**{n: raw[n] for n in names})


@dataclass(frozen=True)
class Source:
    path: str
    sha256: str


@dataclass(frozen=True)
class Remapping:
    context: str
    prefix: str
    path: str

    def argument(self) -> str:
        return (f"{self.context}:" if self.context else "") + f"{self.prefix}={self.path}"


@dataclass(frozen=True)
class Closure:
    entry: str
    sources: tuple[Source, ...]
    remappings: tuple[Remapping, ...]
    source_closure_sha256: str

    @staticmethod
    def parse(raw: Any, fail: Fail) -> "Closure":
        keys = ["entry", "remappings", "source_closure_sha256", "sources"]
        if not isinstance(raw, dict) or sorted(raw) != keys:
            fail(f"--closure: closure.json must have exactly the fields {keys}")
        if not isinstance(raw["entry"], str) or not isinstance(raw["source_closure_sha256"], str):
            fail("--closure: closure.json's entry and source_closure_sha256 must be strings")
        if not isinstance(raw["sources"], list) or not isinstance(raw["remappings"], list):
            fail("--closure: closure.json's sources and remappings must be lists")
        sources = tuple(_record(Source, s, "a source", fail) for s in raw["sources"])
        remappings = tuple(_record(Remapping, r, "a remapping", fail) for r in raw["remappings"])
        closure = Closure(raw["entry"], sources, remappings, raw["source_closure_sha256"])
        if not SHA256.fullmatch(closure.source_closure_sha256):
            fail("--closure: source_closure_sha256 is not a lowercase SHA-256")
        paths = [s.path for s in sources]
        if not paths or len(set(paths)) != len(paths):
            fail("--closure: closure.json lists no source, or a source twice")
        for s in sources:
            if not SHA256.fullmatch(s.sha256):
                fail(f"--closure: {s.path}: {s.sha256!r} is not a lowercase SHA-256")
            if s.path.startswith("/") or "\\" in s.path or any(p in ("", ".", "..") for p in s.path.split("/")):
                fail(f"--closure: {s.path!r} is not a relative path inside the closure")
        if closure.entry not in paths:
            fail(f"--closure: the entry {closure.entry!r} is not a source of the closure")
        return closure


@dataclass(frozen=True)
class Loaded:
    closure: Closure
    contents: dict[str, str]


def load(directory: Path, fail: Fail) -> Loaded:
    try:
        raw = json.loads((directory / "closure.json").read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        fail(f"--closure: cannot read closure.json: {exc}")
    closure = Closure.parse(raw, fail)
    contents = {}
    for s in closure.sources:
        file = directory / "closure" / s.path
        if file.is_symlink() or not file.is_file():
            fail(f"--closure: {s.path} is missing or a symlink")
        data = file.read_bytes()
        if hashlib.sha256(data).hexdigest() != s.sha256:
            fail(f"--closure: {s.path} does not match its SHA-256")
        contents[s.path] = data.decode("utf-8")
    return Loaded(closure, contents)


def request(loaded: Loaded) -> dict[str, Any]:
    return {
        "language": "Solidity",
        "sources": {path: {"content": text} for path, text in loaded.contents.items()},
        "settings": {
            "remappings": [r.argument() for r in loaded.closure.remappings],
            "outputSelection": {"*": {"": ["ast"]}},
        },
    }


@dataclass(frozen=True)
class SolcSource:
    """One source of solc's standard JSON output: its index and its AST."""

    id: int
    ast: dict[str, Any]

    @staticmethod
    def parse(path: str, raw: Any, fail: Fail) -> "SolcSource":
        if not isinstance(raw, dict) or not isinstance(raw.get("id"), int) or not isinstance(raw.get("ast"), dict):
            fail(f"--closure: solc output for {path!r} has no index and AST")
        return SolcSource(raw["id"], raw["ast"])


@dataclass(frozen=True)
class ImportDirective:
    file: str
    source_unit: int | None
    unit_alias: str
    aliases: tuple[tuple[str | None, str | None], ...]  # (foreign name, local name)

    @staticmethod
    def parse(node: dict[str, Any]) -> "ImportDirective":
        aliases = []
        for a in node.get("symbolAliases") or []:
            foreign = a.get("foreign") if isinstance(a, dict) else None
            aliases.append((foreign.get("name") if isinstance(foreign, dict) else None,
                            a.get("local") if isinstance(a, dict) else None))
        unit = node.get("sourceUnit")
        return ImportDirective(str(node.get("file", "")), unit if isinstance(unit, int) else None,
                               str(node.get("unitAlias") or ""), tuple(aliases))


@dataclass(frozen=True)
class Pragma:
    """A pragma directive: its literals, such as ("abicoder", "v1") or ("solidity", "^", "0.8")."""

    literals: tuple[str, ...]

    @staticmethod
    def parse(node: dict[str, Any], path: str, fail: Fail) -> "Pragma":
        literals = node.get("literals")
        if not isinstance(literals, list) or not literals or not all(isinstance(x, str) for x in literals):
            fail(f"--closure: {path}: a pragma without literals")
        return Pragma(tuple(literals))

    def file_local(self) -> bool:
        """Whether it changes how its own file compiles, rather than only constraining the compiler
        version (every `pragma solidity` of the closure holds of the compile, so they all carry over)."""
        return self.literals[0] != "solidity"


@dataclass(frozen=True)
class TopLevel:
    """A child of a SourceUnit: its kind, name and id, and whether a using-for is global."""

    kind: str
    name: str | None
    id: int | None
    is_global: bool

    @staticmethod
    def parse(node: dict[str, Any]) -> "TopLevel":
        name, nid = node.get("name"), node.get("id")
        return TopLevel(str(node.get("nodeType", "")), name if isinstance(name, str) and name else None,
                        nid if isinstance(nid, int) else None, node.get("global") is True)


@dataclass(frozen=True)
class Item:
    """A child of a unit, decoded once: the node itself, its TopLevel record, and its Pragma or
    ImportDirective record when it is one."""

    node: dict[str, Any]
    top: TopLevel
    pragma: Pragma | None
    imp: ImportDirective | None

    @staticmethod
    def parse(node: Any, path: str, fail: Fail) -> "Item":
        if not isinstance(node, dict):
            fail(f"--closure: {path}: a child of the source unit that is not a node")
        top = TopLevel.parse(node)
        return Item(
            node,
            top,
            Pragma.parse(node, path, fail) if top.kind == "PragmaDirective" else None,
            ImportDirective.parse(node) if top.kind == "ImportDirective" else None,
        )


@dataclass(frozen=True)
class Joined:
    """The closure as one SourceUnit AST, and the names of the contracts the entry itself declares:
    the only ones a run of the closure may certify."""

    ast: dict[str, Any]
    entry_contracts: frozenset[str]

    def select(self, contract: str, entry: str, fail: Fail) -> None:
        if contract not in self.entry_contracts:
            fail(f"--closure: {contract!r} is not a contract the entry {entry} declares")


def join(loaded: Loaded, output_sources: Any, fail: Fail) -> Joined:
    """The closure's units as one SourceUnit AST, imported units first."""
    closure = loaded.closure
    if not isinstance(output_sources, dict):
        fail("--closure: solc output has no sources")
    if set(output_sources) != set(loaded.contents):
        fail(f"--closure: solc read other sources than the closure lists: {sorted(set(output_sources) ^ set(loaded.contents))}")
    units = {p: SolcSource.parse(p, output_sources[p], fail) for p in loaded.contents}
    # Every unit's children, decoded once; every check below reads these records.
    items: dict[str, list[Item]] = {}
    for path, unit in units.items():
        children = unit.ast.get("nodes")
        if not isinstance(children, list):
            fail(f"--closure: {path}: the source unit has no list of nodes")
        items[path] = [Item.parse(n, path, fail) for n in children]
    by_id = {u.ast.get("id"): p for p, u in units.items()}
    deps: dict[str, list[str]] = {}
    for path in units:
        deps[path] = []
        for imp in (i.imp for i in items[path] if i.imp is not None):
            if imp.unit_alias:
                fail(f"--closure: {path}: import {imp.file!r} as {imp.unit_alias}: an aliased unit is not joined")
            for foreign, local in imp.aliases:
                if local and local != foreign:
                    fail(f"--closure: {path}: import {{{foreign} as {local}}}: an aliased name is not joined")
            target = by_id.get(imp.source_unit)
            if target is None:
                fail(f"--closure: {path}: import {imp.file!r} resolves to no listed source")
            deps[path].append(target)
    order: list[str] = []
    state: dict[str, int] = {}

    def visit(path: str) -> None:
        if state.get(path):
            return  # done, or an import cycle (solc accepts it): the order within it is the path order
        state[path] = 1
        for dep in sorted(deps[path]):
            visit(dep)
        state[path] = 2
        order.append(path)

    for path in sorted(units):
        visit(path)
    # A file-local pragma would apply to every file once the units are one: refused unless every
    # unit has the same ones, so the join changes no file's compilation.
    local = {
        path: frozenset(i.pragma for i in items[path] if i.pragma is not None and i.pragma.file_local())
        for path in order
    }
    first = order[0]
    for path in order[1:]:
        if local[path] != local[first]:
            diff = sorted(" ".join(x.literals) for x in local[path] ^ local[first])
            fail(f"--closure: {path} and {first} differ in the file-local pragma {diff[0]!r}, which the join would apply to every file")
    seen: dict[str, tuple[str, int | None]] = {}
    nodes: list[dict[str, Any]] = []
    pragmas: set[Pragma] = set()
    for path in order:
        for item in items[path]:
            top = item.top
            if item.imp is not None:
                continue
            if item.pragma is not None:
                if item.pragma in pragmas:
                    continue
                pragmas.add(item.pragma)
            if top.kind == "UsingForDirective" and not top.is_global:
                fail(f"--closure: {path}: a file-level using-for that is not global applies to its own file only")
            if top.kind in TOP_LEVEL_DECLARATIONS:
                if top.name is None:
                    fail(f"--closure: {path}: a top-level {top.kind} without a name")
                if top.name in seen and seen[top.name][1] != top.id:
                    fail(f"--closure: two top-level declarations are named {top.name!r} ({seen[top.name][0]}, {path})")
                seen[top.name] = (path, top.id)
            nodes.append(item.node)
    entry = units[closure.entry].ast
    declared = frozenset(
        i.top.name for i in items[closure.entry] if i.top.kind == "ContractDefinition" and i.top.name is not None
    )
    return Joined(
        {
            "nodeType": "SourceUnit",
            "id": entry.get("id"),
            "absolutePath": closure.entry,
            "src": entry.get("src", "0:0:0"),
            "license": entry.get("license"),
            "exportedSymbols": {},
            "nodes": nodes,
        },
        declared,
    )


def lean_defs(loaded: Loaded, lean_string: Callable[[str], str]) -> list[str]:
    """The closure's identity in the generated module: its digest and each source with its SHA-256."""
    closure = loaded.closure
    pairs = ", ".join(
        f"({lean_string(s.path)}, {lean_string(s.sha256)})"
        for s in sorted(closure.sources, key=lambda s: s.path.encode())
    )
    return [
        f"def importedClosureSha256 : String := {lean_string(closure.source_closure_sha256)}",
        "",
        f"def importedClosureSources : List (String × String) := [{pairs}]",
        "",
    ]
