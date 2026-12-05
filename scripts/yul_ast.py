"""solc's Yul AST, decoded once into typed values.

An inline assembly block of solc's (or solar's) AST JSON is decoded into the dataclasses below
before anything reads it. Every Yul node kind and external reference has a closed field set,
which solc and solar both emit: a node with another field, of another kind or of the wrong type
does not decode (DecodeError), and callers refuse the block rather than read it. The variable
declarations a block names are decoded with the fields the Yul fragment check reads; the rest of
that node is an open set across solc versions and is not decoded.

solar keeps the same module (tools/certify/yul_ast.py), and its Rust facts export decodes the same
AST with the same field sets (crates/cli/src/certify_facts/yul.rs).
"""

from __future__ import annotations

from dataclasses import dataclass

COMMON = ("src", "nativeSrc")

# Each Yul node kind's fields besides nodeType, src and nativeSrc, by what they hold: "node" (one
# node), "node?" (one node or absent), "nodes" (a list of nodes, absent as empty), "str?" (a string
# or absent), "case" (a literal node or "default").
YUL_FIELDS: dict[str, dict[str, str]] = {
    "YulBlock": {"statements": "nodes"},
    "YulVariableDeclaration": {"value": "node?", "variables": "nodes"},
    "YulAssignment": {"value": "node?", "variableNames": "nodes"},
    "YulExpressionStatement": {"expression": "node"},
    "YulIf": {"body": "node", "condition": "node"},
    "YulSwitch": {"cases": "nodes", "expression": "node"},
    "YulCase": {"body": "node", "value": "case"},
    "YulForLoop": {"body": "node", "condition": "node", "post": "node", "pre": "node"},
    "YulBreak": {},
    "YulContinue": {},
    "YulLeave": {},
    "YulFunctionDefinition": {
        "body": "node",
        "name": "str?",
        "parameters": "nodes",
        "returnVariables": "nodes",
    },
    "YulFunctionCall": {"arguments": "nodes", "functionName": "node?"},
    "YulIdentifier": {"name": "str?"},
    "YulLiteral": {"hexValue": "str?", "kind": "str?", "type": "str?", "value": "str?"},
    "YulTypedName": {"name": "str?", "type": "str?"},
}


class DecodeError(ValueError):
    """A value outside solc's Yul AST."""


@dataclass(frozen=True)
class Yul:
    """A Yul node: its kind, its string fields, its node fields by name, and its children in the
    order of their field names (the order of solc's sorted JSON, which generic.py's walk and the
    Rust export both follow)."""

    kind: str
    strings: tuple[tuple[str, str | None], ...]
    nodes: tuple[tuple[str, tuple[Yul, ...]], ...]

    def string(self, field: str) -> str | None:
        return dict(self.strings).get(field)

    def field(self, field: str) -> tuple[Yul, ...]:
        return dict(self.nodes).get(field, ())

    def preorder(self) -> list[Yul]:
        out = [self]
        for _, children in self.nodes:
            for c in children:
                out.extend(c.preorder())
        return out


@dataclass(frozen=True)
class ExternalReference:
    declaration: int | None
    src: str | None
    is_offset: bool
    is_slot: bool
    suffix: str | None
    value_size: int | None


@dataclass(frozen=True)
class InlineAssembly:
    ast: Yul | None
    flags: tuple[str, ...]
    references: tuple[ExternalReference, ...]


@dataclass(frozen=True)
class VarDecl:
    name: str | None
    type_identifier: str | None
    type_string: str | None
    state_variable: bool
    constant: bool
    mutability: str | None
    storage_location: str | None


def _object(v, what: str) -> dict:
    if not isinstance(v, dict):
        raise DecodeError(f"{what}: not an object")
    return v


def _closed(d: dict, what: str, allowed) -> None:
    extra = sorted(set(d) - set(allowed))
    if extra:
        raise DecodeError(f"{what}: unknown field {extra[0]}")


def _opt(d: dict, key: str, ty, what: str):
    v = d.get(key)
    if v is not None and (not isinstance(v, ty) or (ty is int and isinstance(v, bool))):
        raise DecodeError(f"{what}: {key} is not a {ty.__name__}")
    return v


def decode_yul(v) -> Yul:
    d = _object(v, "Yul node")
    kind = d.get("nodeType")
    if kind not in YUL_FIELDS:
        raise DecodeError(f"Yul node: unknown kind {kind!r}")
    fields = YUL_FIELDS[kind]
    _closed(d, kind, ("nodeType", *COMMON, *fields))
    strings = [(k, _opt(d, k, str, kind)) for k in COMMON]
    nodes = []
    for name in sorted(fields):
        how, raw = fields[name], d.get(name)
        if how == "str?":
            strings.append((name, _opt(d, name, str, kind)))
        elif how == "node":
            if raw is None:
                raise DecodeError(f"{kind}: missing {name}")
            nodes.append((name, (decode_yul(raw),)))
        elif how == "node?":
            nodes.append((name, () if raw is None else (decode_yul(raw),)))
        elif how == "nodes":
            if raw is not None and not isinstance(raw, list):
                raise DecodeError(f"{kind}: {name} is not a list")
            nodes.append((name, tuple(decode_yul(x) for x in raw or [])))
        elif how == "case":
            if raw == "default":
                nodes.append((name, ()))
            else:
                nodes.append((name, (decode_yul(raw),)))
    return Yul(kind, tuple(strings), tuple(nodes))


def decode_reference(v) -> ExternalReference:
    d = _object(v, "external reference")
    _closed(
        d,
        "external reference",
        ("declaration", "src", "isOffset", "isSlot", "suffix", "valueSize"),
    )
    return ExternalReference(
        declaration=_opt(d, "declaration", int, "external reference"),
        src=_opt(d, "src", str, "external reference"),
        is_offset=bool(_opt(d, "isOffset", bool, "external reference")),
        is_slot=bool(_opt(d, "isSlot", bool, "external reference")),
        suffix=_opt(d, "suffix", str, "external reference"),
        value_size=_opt(d, "valueSize", int, "external reference"),
    )


def decode_block(v) -> InlineAssembly:
    d = _object(v, "InlineAssembly")
    _closed(
        d,
        "InlineAssembly",
        (
            "nodeType",
            "AST",
            "flags",
            "externalReferences",
            "evmVersion",
            "documentation",
            "id",
            "src",
        ),
    )
    flags = d.get("flags") or []
    refs = d.get("externalReferences") or []
    if not isinstance(flags, list) or not all(isinstance(f, str) for f in flags):
        raise DecodeError("InlineAssembly: flags are not strings")
    if not isinstance(refs, list):
        raise DecodeError("InlineAssembly: externalReferences is not a list")
    ast = d.get("AST")
    return InlineAssembly(
        ast=decode_yul(ast) if ast else None,
        flags=tuple(flags),
        references=tuple(decode_reference(r) for r in refs),
    )


def ast_nodes(tree, kind: str) -> list:
    """The AST JSON nodes of kind KIND anywhere in TREE, for decode_block or decode_var to read: the
    rest of solc's AST is not decoded here."""
    out = []
    stack = [tree]
    while stack:
        v = stack.pop()
        if isinstance(v, dict):
            if v.get("nodeType") == kind:
                out.append(v)
            stack.extend(reversed(list(v.values())))
        elif isinstance(v, list):
            stack.extend(reversed(v))
    return out


def node_id(v) -> int:
    """The id of the AST JSON node V."""
    i = _object(v, "AST node").get("id")
    if not isinstance(i, int) or isinstance(i, bool):
        raise DecodeError("AST node: id is not an integer")
    return i


# source_facts.json (solar-certify schema, kind source_facts), as Certify's form states it
# (Certify/Schema/Form.lean: sourceFacts, span, envelope): every field present, no other, each of
# its JSON type. A boolean is a JSON boolean and an integer a JSON integer (not a boolean, not a
# string); nothing is coerced by truthiness.

U32 = 2**32


def _exact(d: dict, what: str, fields) -> None:
    """D has exactly FIELDS: an unknown or a missing one does not decode."""
    _closed(d, what, fields)
    missing = sorted(set(fields) - set(d))
    if missing:
        raise DecodeError(f"{what}: missing {missing[0]}")


def _req(d: dict, key: str, ty, what: str):
    """The field KEY of D (present, checked by _exact) as a JSON value of type TY."""
    v = d[key]
    if ty is int:
        if not isinstance(v, int) or isinstance(v, bool):
            raise DecodeError(f"{what}: {key} is not an integer")
    elif ty is bool:
        if not isinstance(v, bool):
            raise DecodeError(f"{what}: {key} is not a boolean")
    elif not isinstance(v, ty):
        raise DecodeError(f"{what}: {key} is not a {ty.__name__}")
    return v


def _u32(d: dict, key: str, what: str) -> int:
    v = _req(d, key, int, what)
    if not 0 <= v < U32:
        raise DecodeError(f"{what}: {key} is not a u32")
    return v


@dataclass(frozen=True)
class Span:
    column: int
    end: int
    file: str
    line: int
    start: int


def decode_span(v) -> Span:
    d = _object(v, "span")
    _exact(d, "span", ("column", "end", "file", "line", "start"))
    return Span(
        column=_u32(d, "column", "span"),
        end=_u32(d, "end", "span"),
        file=_req(d, "file", str, "span"),
        line=_u32(d, "line", "span"),
        start=_u32(d, "start", "span"),
    )


@dataclass(frozen=True)
class Feature:
    """A construct outside the certified subset, as source_facts.json records it."""

    feature: str
    detail: str
    creation_only: bool
    span: Span


def decode_feature(v) -> Feature:
    d = _object(v, "feature")
    _exact(d, "feature", ("creation_only", "detail", "feature", "span"))
    return Feature(
        feature=_req(d, "feature", str, "feature"),
        detail=_req(d, "detail", str, "feature"),
        creation_only=_req(d, "creation_only", bool, "feature"),
        span=decode_span(_req(d, "span", dict, "feature")),
    )


def _u16(d: dict, key: str, what: str) -> int:
    v = _req(d, key, int, what)
    if not 0 <= v < 2**16:
        raise DecodeError(f"{what}: {key} is not a u16")
    return v


def _opt_u32(d: dict, key: str, what: str) -> int | None:
    """The field KEY of D: null (the schema's None) or a u32."""
    return None if d[key] is None else _u32(d, key, what)


def _opt_str(d: dict, key: str, what: str) -> str | None:
    return None if d[key] is None else _req(d, key, str, what)


def _canonical_int(s: str, key: str, what: str) -> int:
    """The schema's int (Form.int): a canonical decimal string, an optional minus and ASCII digits
    without leading zeros, as Lean's toString writes it back (so neither -0, +1, 01 nor 1_0)."""
    body = s[1:] if s.startswith("-") else s
    if not body or not all("0" <= c <= "9" for c in body) or (len(body) > 1 and body[0] == "0") or s == "-0":
        raise DecodeError(f"{what}: {key} {s!r} is not a canonical decimal integer")
    return int(s)


def _int(d: dict, key: str, what: str) -> int:
    return _canonical_int(_req(d, key, str, what), key, what)


def _opt_int(d: dict, key: str, what: str) -> int | None:
    return None if d[key] is None else _int(d, key, what)


def _enum(d: dict, key: str, names: tuple[str, ...], what: str) -> str:
    v = _req(d, key, str, what)
    if v not in names:
        raise DecodeError(f"{what}: {key} {v!r} is not one of {', '.join(names)}")
    return v


def _strs(d: dict, key: str, what: str) -> tuple[str, ...]:
    """The field KEY of D: a list of strings."""
    vs = _req(d, key, list, what)
    if not all(isinstance(v, str) for v in vs):
        raise DecodeError(f"{what}: {key} entry is not a str")
    return tuple(vs)


@dataclass(frozen=True)
class Bound:
    """A loop counter's bound (loops::Bound, Form.bound): a literal or a storage slot (a schema int),
    an argument index (u32) or another expression (its text)."""

    kind: str
    value: int | str


def decode_bound(v) -> Bound:
    d = _object(v, "bound")
    if len(d) != 1:
        raise DecodeError("bound: not one constructor")
    (tag,) = d
    if tag in ("literal", "slot"):
        return Bound(tag, _int(d, tag, "bound"))
    if tag == "arg":
        return Bound(tag, _u32(d, tag, "bound"))
    if tag == "other":
        return Bound(tag, _req(d, tag, str, "bound"))
    raise DecodeError(f"bound: unknown constructor {tag}")


@dataclass(frozen=True)
class Counter:
    """A loop's counter, as Form.sourceFacts states it."""

    bits: int
    checked: bool
    cmp: str
    init: Bound
    limit: Bound
    step: str
    var: str


COUNTER_FIELDS = ("bits", "checked", "cmp", "init", "limit", "step", "var")
CMPS = ("lt", "le", "ne", "gt", "ge")
STEPS = ("increment", "decrement")


def decode_counter(v) -> Counter:
    d = _object(v, "counter")
    _exact(d, "counter", COUNTER_FIELDS)
    return Counter(
        bits=_u16(d, "bits", "counter"),
        checked=_req(d, "checked", bool, "counter"),
        cmp=_enum(d, "cmp", CMPS, "counter"),
        init=decode_bound(d["init"]),
        limit=decode_bound(d["limit"]),
        step=_enum(d, "step", STEPS, "counter"),
        var=_req(d, "var", str, "counter"),
    )


@dataclass(frozen=True)
class Exit:
    """A way out of a loop other than its condition."""

    kind: str
    span: Span


EXIT_KINDS = ("break", "continue", "return", "revert", "require", "assert")


def decode_exit(v) -> Exit:
    d = _object(v, "exit")
    _exact(d, "exit", ("kind", "span"))
    return Exit(kind=_enum(d, "kind", EXIT_KINDS, "exit"), span=decode_span(_req(d, "span", dict, "exit")))


@dataclass(frozen=True)
class Loop:
    """A loop of source_facts.json, every field Form.sourceFacts gives it."""

    body: tuple[str, ...]
    counter: Counter | None
    creation_only: bool
    depth: int
    exits: tuple[Exit, ...]
    function: str
    invariants: tuple[str, ...]
    kind: str
    parent: int | None
    span: Span
    trip_count: int | None


LOOP_FIELDS = (
    "body",
    "counter",
    "creation_only",
    "depth",
    "exits",
    "function",
    "invariants",
    "kind",
    "parent",
    "span",
    "trip_count",
)
LOOP_KINDS = ("for", "while", "doWhile")


def decode_loop(v) -> Loop:
    d = _object(v, "loop")
    _exact(d, "loop", LOOP_FIELDS)
    return Loop(
        body=_strs(d, "body", "loop"),
        counter=None if d["counter"] is None else decode_counter(d["counter"]),
        creation_only=_req(d, "creation_only", bool, "loop"),
        depth=_u32(d, "depth", "loop"),
        exits=tuple(decode_exit(e) for e in _req(d, "exits", list, "loop")),
        function=_req(d, "function", str, "loop"),
        invariants=_strs(d, "invariants", "loop"),
        kind=_enum(d, "kind", LOOP_KINDS, "loop"),
        parent=_opt_u32(d, "parent", "loop"),
        span=decode_span(_req(d, "span", dict, "loop")),
        trip_count=_opt_int(d, "trip_count", "loop"),
    )


@dataclass(frozen=True)
class Recursion:
    """A recursion cycle of source_facts.json: its measure, its functions and where it is."""

    decreases: str | None
    functions: tuple[str, ...]
    span: Span


def decode_recursion(v) -> Recursion:
    d = _object(v, "recursion")
    _exact(d, "recursion", ("decreases", "functions", "span"))
    return Recursion(
        decreases=_opt_str(d, "decreases", "recursion"),
        functions=_strs(d, "functions", "recursion"),
        span=decode_span(_req(d, "span", dict, "recursion")),
    )


# The versions Certify reads a source_facts document at (Certify/Schema/Document.lean: readVersions,
# every kind but asm_cert and creation_code: 2.4 to 2.7; parseVersion refuses leading zeros, so each
# has this one spelling). Its body has the same shape at each.
SOURCE_FACTS_VERSIONS = ("2.4", "2.5", "2.6", "2.7")


@dataclass(frozen=True)
class SourceFacts:
    """A source_facts.json body: its contract, features, loops and recursion cycles, each decoded."""

    contract: str
    features: tuple[Feature, ...]
    loops: tuple[Loop, ...]
    recursion: tuple[Recursion, ...]


def decode_source_facts(doc) -> SourceFacts:
    """A source_facts.json document: the solar-certify envelope of kind source_facts at a version
    Certify reads, its body."""
    d = _object(doc, "source_facts")
    _exact(d, "source_facts", ("body", "kind", "schema", "version"))
    schema = _req(d, "schema", str, "source_facts")
    kind = _req(d, "kind", str, "source_facts")
    version = _req(d, "version", str, "source_facts")
    if schema != "solar-certify" or kind != "source_facts":
        raise DecodeError("source_facts: not a solar-certify source_facts document")
    if version not in SOURCE_FACTS_VERSIONS:
        raise DecodeError(
            f"source_facts: version {version!r} is not readable at version {' or '.join(SOURCE_FACTS_VERSIONS)}"
        )
    body = _req(d, "body", dict, "source_facts")
    _exact(body, "source_facts body", ("contract", "features", "loops", "recursion"))
    features = _req(body, "features", list, "source_facts body")
    loops = _req(body, "loops", list, "source_facts body")
    recursion = _req(body, "recursion", list, "source_facts body")
    return SourceFacts(
        contract=_req(body, "contract", str, "source_facts body"),
        features=tuple(decode_feature(f) for f in features),
        loops=tuple(decode_loop(x) for x in loops),
        recursion=tuple(decode_recursion(x) for x in recursion),
    )


def decode_features(doc) -> tuple[Feature, ...]:
    """The features of a source_facts.json document (decode_source_facts)."""
    return decode_source_facts(doc).features


def decode_var(v) -> VarDecl | None:
    """The declaration v, or None when it is not a VariableDeclaration."""
    d = _object(v, "declaration")
    if d.get("nodeType") != "VariableDeclaration":
        return None
    td = _object(d.get("typeDescriptions") or {}, "typeDescriptions")
    _closed(td, "typeDescriptions", ("typeIdentifier", "typeString"))
    return VarDecl(
        name=_opt(d, "name", str, "declaration"),
        type_identifier=_opt(td, "typeIdentifier", str, "typeDescriptions"),
        type_string=_opt(td, "typeString", str, "typeDescriptions"),
        state_variable=bool(_opt(d, "stateVariable", bool, "declaration")),
        constant=bool(_opt(d, "constant", bool, "declaration")),
        mutability=_opt(d, "mutability", str, "declaration"),
        storage_location=_opt(d, "storageLocation", str, "declaration"),
    )
