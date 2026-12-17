"""Make one local edit in a clean R39 ProofData tape, not a Lean environment."""

import hashlib
import json


def compact(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"),
                      allow_nan=False).encode()


def names_of(tape):
    names = [()]
    for step in tape["names"]:
        tag, part = next(iter(step.items()))
        component = part["text"] if tag == "str" else part["index"]
        names.append(names[part["parent"]] + (component,))
    return names


def literal_hash(tape, names, root):
    """Audit.canon false on closed translation literals, plus our anonymous pi."""
    def name(index):
        parts = ["s%d:%s" % (len(p.encode()), p) if isinstance(p, str) else "n%d" % p
                 for p in names[index]]
        return "(name" + "".join(" " + p for p in parts) + ")"

    def level(index):
        if not index:
            return "z"
        tag, fields = next(iter(tape["levels"][index - 1].items()))
        if tag == "succ":
            return "(succ %s)" % level(fields["level"])
        if tag == "param":
            return "(param %s)" % name(fields["name"])
        if tag in ("max", "imax"):
            return "(%s %s %s)" % (tag, level(fields["left"]), level(fields["right"]))
        raise ValueError("unknown level")

    # Traverse the expanded expression iteratively; a literal source list can be deep.
    sha = hashlib.sha256()
    todo = [root]
    while todo:
        item = todo.pop()
        if isinstance(item, str):
            sha.update(item.encode())
            continue
        tag, f = next(iter(tape["terms"][item].items()))
        if tag == "app":
            todo.extend([")", f["arg"], " ", f["fn"], "(app "])
        elif tag == "const":
            ls = " ".join(map(level, f["levels"]))
            todo.append("(const %s [%s])" % (name(f["name"]), ls))
        elif tag == "nat":
            todo.append("(nat %s)" % f["digits"])
        elif tag == "str":
            s = f["text"]
            todo.append("(str %d:%s)" % (len(s.encode()), s))
        elif tag == "pi" and f["name"] == f["binder"] == 0:
            todo.extend([")", f["body"], " ", f["type"], "(pi (name) Lean.BinderInfo.default "])
        else:
            raise ValueError("unsupported literal form: " + tag)
    return sha.hexdigest()


# Only these are TERM references. In particular do not bump names, universe
# levels, projection indices, binder tags, bvars, numeric literals or heights.
REFS = {
    "app": ("fn", "arg"), "lam": ("type", "body"), "pi": ("type", "body"),
    "letE": ("type", "value", "body"), "proj": ("body",),
    "const": (), "nat": (), "str": (), "sort": (), "bvar": (),
}


def wrap(tape, decl, node):
    """Insert a fresh parent exactly where ProofData.encode first visits it.

    On a canonical tape the visited term prefix ends at the largest type/body
    index visited so far. The wrapper refers only to an existing body and uses
    no additional names/levels. No original nodes become unreachable.
    """
    if node in tape["terms"]:
        raise ValueError("wrapper already present in tape")
    at = 0
    for row in tape["decls"]:
        at = max(at, row["type"] + 1, row["body"] + 1)
        if row is decl:
            break
    for term in tape["terms"][at:]:
        tag, f = next(iter(term.items()))
        for key in REFS[tag]:
            if f[key] >= at:
                f[key] += 1
    for row in tape["decls"]:
        for key in ("type", "body"):
            if row[key] >= at:
                row[key] += 1
    tape["terms"].insert(at, node)
    decl["body"] = at


def mutate(path, leaf, case):
    raw = path.read_bytes()
    tape = json.loads(raw)
    if compact(tape) + b"\n" != raw:
        raise ValueError("clean proof JSON does not round-trip")
    names = names_of(tape)
    target = (("Translation", "r" + leaf["subject"]["request"], "Statement")
              if case == "statement" else ("Translation", "Batch", "final"))
    decl, = [d for d in tape["decls"] if names[d["name"]] == target]
    old = decl["body"]
    detail = {"declaration": ".".join(target), "old_body": old}
    if case == "statement":
        # Substitute the tautology P → P at a leaf WITHOUT changing its name,
        # its declared type Prop, or the batch's conjunction of leaf names.
        before = literal_hash(tape, names, old)
        if before != leaf["subject"]["statement"] or decl["kind"] == "proof":
            raise ValueError("unexpected statement or literal digest")
        wrap(tape, decl, {"pi": {"binder": 0, "name": 0, "type": old, "body": old}})
        after = literal_hash(tape, names, decl["body"])
        leaf["subject"]["statement"] = after
        detail.update(old_statement=before, new_statement=after)
    elif case == "proof" and decl["kind"] == "proof":
        # A closed, ill-typed self-application with exactly the same dependencies.
        wrap(tape, decl, {"app": {"fn": old, "arg": old}})
    else:
        raise ValueError("unexpected proof declaration")
    detail["new_body"] = decl["body"]
    path.write_bytes(compact(tape) + b"\n")
    return detail
