#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs pycryptodome)
    python3 scripts/check.py --write    writes generated files instead of comparing them
    python3 scripts/check.py --built    records the Lean sources as built: run after `lake build` succeeds

Checks:
- formal/Scheme/Spec.lean parameters and EIP-8479 domain separation tags match scripts/scheme.py;
- formal/StatementsCheck.lean matches scripts/StatementsCheck.lean.in + scripts/scheme.py;
- formal/comparator.json matches the headline theorems in formal/AxiomsCheck.lean and formal/Challenge.lean;
- formal/lakefile.toml and formal/**/*.lean do not enable debug.skipKernelTC;
- README.md parameter and cost rows match scripts/scheme.py;
- scripts/leanda.py self-tests pass and match formal/Tests/Vectors.lean;
- formal/BUILT matches the current Lean sources in formal/.
"""

import glob
import hashlib
import json
import os
import re
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE]

import scheme as S

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- formal/BUILT

FORMAL = os.path.join(ROOT, "formal")
sources = sorted(
    p for p in glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True)
    if "/.lake/" not in p
)
for extra in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "comparator.json"):
    ep = os.path.join(FORMAL, extra)
    if os.path.exists(ep):
        sources.append(ep)
sources.sort()
h = hashlib.sha256()
for p in sources:
    rel = os.path.relpath(p, FORMAL).encode("utf-8")
    data = open(p, "rb").read()
    h.update(rel + b"\x00" + str(len(data)).encode("ascii") + b"\x00" + data)
built = h.hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(
    os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
    "formal/ changed since the build that formal/BUILT records: build it, then `python3 scripts/check.py --built`",
)

# ---------------------------------------------------------------- generated formal/StatementsCheck.lean

parameters = dict(
    logK=S.LOG_K,
    logM=S.LOG_M,
    cellSymbols=S.CELL_SYMBOLS,
    cellsPerRow=S.CELLS_PER_ROW,
    merkleDepth=S.MERKLE_DEPTH,
)
domains = dict(
    merkleLeafDomain=list(S.MERKLE_LEAF_DOMAIN_V1),
    merkleNodeDomain=list(S.MERKLE_NODE_DOMAIN_V1),
    blobBatchDomain=list(S.BLOB_BATCH_DOMAIN_V1),
    challengeDomain=list(S.LEANDA_CHALLENGE_V1),
    publicInputDomain=list(S.LEANDA_PUBLIC_INPUT_V1),
)


def fmt_byte_list(bs):
    return "[" + ", ".join(f"0x{b:02x}" for b in bs) + "]"


figures = {
    "POSITION_BINDING_EXP": S.POSITION_BINDING_EXP,
    "MEMBERSHIP_LINEAR_EXP": S.MEMBERSHIP_LINEAR_EXP,
    "MEMBERSHIP_QUAD_EXP": S.MEMBERSHIP_QUAD_EXP,
    "VERIFY_CELL_PERMS": S.VERIFY_CELL_PERMS,
    "BLOB_ROOT_PERMS": S.BLOB_ROOT_PERMS,
    "PARAMETERS": (
        "".join(f"example : LeanDa.{k} = {v} := rfl\n" for k, v in parameters.items())
        + f"example : LeanDa.pqVersion = 0x{S.PQ_VERSION:02x} := rfl\n"
        + "".join(f"example : LeanDa.{k} = {fmt_byte_list(v)} := rfl\n" for k, v in domains.items())
    ),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace(f"@{name}@", str(value))

generated = {"formal/StatementsCheck.lean": statements}


def sync_prefixed_lines(text, replacements):
    lines = text.splitlines(keepends=True)
    missing = []
    for prefix, replacement in replacements:
        hits = [i for i, line in enumerate(lines) if line.startswith(prefix)]
        if len(hits) != 1:
            missing.append((prefix, len(hits)))
        else:
            eol = "\n" if lines[hits[0]].endswith("\n") else ""
            lines[hits[0]] = replacement + eol
    return "".join(lines), missing


def render_readme():
    def row(prop, val):
        return f"| {prop:<19} | {val:<74} |"

    repls = [
        ("| Blob payload        | ", row("Blob payload", f"2^{S.LOG_K} = {S.BLOB_SYMBOLS:,} symbols ({S.BLOB_BYTES // 1024} KiB, 16 B per GF(2^128) symbol)")),
        ("| Extended blob       | ", row("Extended blob", f"2^{S.LOG_M} = {S.CODEWORD_SYMBOLS:,} symbols ({S.CODEWORD_BYTES // 1024} KiB, rate 1/2 systematic)")),
        ("| Sampling cell       | ", row("Sampling cell", f"2^{S.LOG_CELL_SYMBOLS} = {S.CELL_SYMBOLS:,} symbols ({S.CELL_BYTES // 1024} KiB); {S.CELLS_PER_ROW} cells/blob (any 64 recover)")),
        ("| Batch size          | ", row("Batch size", "Unbounded r >= 0 blobs (length-prefixed flat batch commitment)")),
        ("| Cell opening        | ", row("Cell opening", f"{S.MERKLE_DEPTH} Merkle siblings ({S.MERKLE_DEPTH * S.DIGEST_BYTES} B; per-blob depth-{S.MERKLE_DEPTH} domain-separated tree)")),
        ("| Position binding    | ", row("Position binding", f"Q^2 / 2^{S.POSITION_BINDING_EXP} (~128-bit) in the random permutation model")),
        ("| Membership sound    | ", row("Membership sound", f"(Q + 1) / 2^{S.MEMBERSHIP_LINEAR_EXP} + (r + 4) * (Q + relationCalls r)^2 / 2^{S.MEMBERSHIP_QUAD_EXP} in the RPM")),
        ("| Honest costs        | ", row("Honest costs", f"verifyCell: {S.VERIFY_CELL_PERMS} perms · blobRoot: {S.BLOB_ROOT_PERMS:,} perms · relation(r): {S.BLOB_ROOT_PERMS:,}r + 3*batch(r)")),
    ]
    readme_path = os.path.join(ROOT, "README.md")
    if not os.path.exists(readme_path):
        return {}, [("README.md", "<file missing>", 0)]
    updated, misses = sync_prefixed_lines(open(readme_path).read(), repls)
    return {"README.md": updated}, [("README.md", p, c) for p, c in misses]


readme_files, readme_missing = render_readme()
if "--write" in sys.argv:
    for path, text in generated.items():
        full = os.path.join(ROOT, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        if not os.path.exists(full) or read(path) != text:
            open(full, "w").write(text)
            print("written:", path)
    if not readme_missing:
        for path, text in readme_files.items():
            full = os.path.join(ROOT, path)
            if not os.path.exists(full) or read(path) != text:
                open(full, "w").write(text)
                print("written:", path)
    sys.exit(0)

if readme_missing:
    for rel, prefix, count in readme_missing:
        check(False, f"{rel}: expected 1 line starting with {prefix!r}, found {count}")
else:
    generated.update(readme_files)

for path, text in generated.items():
    now = read(path) if os.path.exists(os.path.join(ROOT, path)) else ""
    if now != text:
        lines = [i + 1 for i, (a, b) in enumerate(zip(now.split("\n"), text.split("\n"))) if a != b]
        where = f"from line {lines[0]}" if lines else "the lengths differ"
        check(False, f"{path} is stale ({where}): `python3 scripts/check.py --write`")

# ---------------------------------------------------------------- formal/comparator.json & Challenge.lean

comp_cfg = json.loads(read("formal", "comparator.json"))
check(
    comp_cfg.get("challenge_module") == "Challenge",
    f"formal/comparator.json challenge_module must be 'Challenge', got {comp_cfg.get('challenge_module')!r}",
)
check(
    comp_cfg.get("solution_module") == "leanDA",
    f"formal/comparator.json solution_module must be 'leanDA', got {comp_cfg.get('solution_module')!r}",
)
check(
    comp_cfg.get("permitted_axioms") == ["propext", "Quot.sound", "Classical.choice"],
    f"formal/comparator.json permitted_axioms must be ['propext', 'Quot.sound', 'Classical.choice'], got {comp_cfg.get('permitted_axioms')!r}",
)
comp_theorems = comp_cfg.get("theorem_names", [])
axioms_src = read("formal", "AxiomsCheck.lean")
headline_theorems = re.findall(r"^#print axioms (leanDA\.[A-Za-z0-9_]+)\s*$", axioms_src, re.M)
check(
    comp_theorems == headline_theorems,
    f"formal/comparator.json theorem_names ({comp_theorems}) do not match headline theorems in formal/AxiomsCheck.lean ({headline_theorems})",
)
challenge_src = read("formal", "Challenge.lean")
check(
    re.search(r"^\s*(?:public\s+)?import\s+Proof\b", challenge_src, re.M) is None,
    "formal/Challenge.lean must not import any Proof module",
)
for thm in comp_theorems:
    short = thm.removeprefix("leanDA.")
    check(
        re.search(rf"^theorem\s+{re.escape(short)}\b", challenge_src, re.M) is not None,
        f"formal/Challenge.lean is missing `theorem {short}` from formal/comparator.json",
    )

# Check that debug.skipKernelTC is not enabled in formal/lakefile.toml or any Lean source file.
check("skipKernelTC" not in read("formal", "lakefile.toml"), "formal/lakefile.toml mentions skipKernelTC")
for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, "formal")):
    dirnames[:] = [d for d in dirnames if d != ".lake"]
    for fn in filenames:
        if not fn.endswith(".lean"):
            continue
        rel = os.path.relpath(os.path.join(dirpath, fn), ROOT)
        src = open(os.path.join(dirpath, fn)).read()
        if rel in ("formal/StatementsCheck.lean", "formal/leanDA.lean"):
            check(
                re.search(r"set_option\s+debug\.skipKernelTC\b", src) is None,
                f"{rel} sets debug.skipKernelTC",
            )
        else:
            check("skipKernelTC" not in src, f"{rel} mentions skipKernelTC")

# ---------------------------------------------------------------- Cross-language KAT check & Python self-test (unless --fast)

def _check_lean_vectors(leanda_mod):
    vectors = read("formal", "Tests", "Vectors.lean")
    keccak_tests = read("formal", "Tests", "Keccak.lean")

    def fmt_lanes(digest):
        lanes = struct.unpack("<4Q", digest)
        return "#v[" + ", ".join(f"0x{w:016x}" for w in lanes) + "]"

    def fmt_sym(sym):
        return f"F.ofLimbs ⟨0x{sym[0]:016x}⟩ ⟨0x{sym[1]:016x}⟩"

    # 1. Digests
    expected = {
        "katRoot0": fmt_lanes(leanda_mod.KAT_ROOT0),
        "katRoot1": fmt_lanes(leanda_mod.KAT_ROOT1),
        "katBatchCommitment": fmt_lanes(leanda_mod.KAT_BATCH_COMMITMENT),
        "katChallengeSeed": fmt_lanes(leanda_mod.KAT_CHALLENGE_SEED),
        "katPublicInputHash": fmt_lanes(leanda_mod.KAT_PUBLIC_INPUT_HASH),
    }
    for name, val in expected.items():
        m = re.search(rf"private def {name} : Digest256 :=\s*\n\s*(#v\[[^\]]+\])", vectors)
        check(m is not None and m.group(1) == val, f"formal/Tests/Vectors.lean:{name} does not match scripts/leanda.py")

    # 2. Challenges and versioned hash
    for name, sym in (("katChallenge0", leanda_mod.KAT_CHALLENGE0), ("katChallenge1", leanda_mod.KAT_CHALLENGE1)):
        m = re.search(rf"private def {name} : F :=\s*\n\s*(F\.ofLimbs[^\n]+)", vectors)
        check(m is not None and m.group(1).strip() == fmt_sym(sym), f"formal/Tests/Vectors.lean:{name} does not match scripts/leanda.py")

    expected_vh0 = "[" + ", ".join(f"0x{b:02x}" for b in leanda_mod.KAT_VERSIONED_HASH0) + "]"
    m_vh = re.search(r"private def katVersionedHash0 : List UInt8 :=\s*\n\s*(\[[^\]]+\])", vectors)
    check(m_vh is not None and m_vh.group(1) == expected_vh0, "formal/Tests/Vectors.lean:katVersionedHash0 does not match scripts/leanda.py")

    # 3. Full cell (128 symbols at col=77) and 7-sibling Merkle opening
    blob0 = [((i + 1) & leanda_mod.MASK64, ((i * 7 + 3) ^ 0xA5A5) & leanda_mod.MASK64) for i in range(S.BLOB_SYMBOLS)]
    cw0 = leanda_mod.encode_row(blob0)
    cells0 = leanda_mod.row_cells(cw0)
    cell77_syms = cw0[77 * S.CELL_SYMBOLS : 78 * S.CELL_SYMBOLS]
    path77 = leanda_mod.compute_cell_path(cells0, 77)

    m_cell = re.search(r"private def katCellArray : Array Symbol := #\[(.*?)\n\]", vectors, re.S)
    lean_cell_lines = [line.strip().rstrip(",") for line in m_cell.group(1).splitlines() if line.strip()] if m_cell else []
    check(
        lean_cell_lines == [fmt_sym(sym) for sym in cell77_syms],
        "formal/Tests/Vectors.lean:katCellArray does not match scripts/leanda.py cell 77",
    )

    m_open = re.search(r"private def katOpening : CellOpening := ⟨\[(.*?)\n\]⟩", vectors, re.S)
    lean_open_lines = [line.strip().rstrip(",") for line in m_open.group(1).splitlines() if line.strip()] if m_open else []
    check(
        lean_open_lines == [fmt_lanes(sib) for sib in path77],
        "formal/Tests/Vectors.lean:katOpening does not match scripts/leanda.py path for col 77",
    )

    # 4. Dual codeword samples
    for idx, sym in leanda_mod.KAT_DUAL_SAMPLES.items():
        pat = rf"#guard dualCodewordAt katChallenge0 ⟨{idx}, by decide⟩ == {re.escape(fmt_sym(sym))}(?:\s|$)"
        check(re.search(pat, vectors) is not None, f"formal/Tests/Vectors.lean missing dualCodewordAt sample {idx}")

    # 5. Keccak-256 rate-boundary KATs (135 B and 136 B)
    for n in (135, 136):
        want = fmt_lanes(leanda_mod.keccak256(bytes(range(n))))
        pat = rf"#guard keccak256 \(\(List\.range {n}\)\.map UInt8\.ofNat\) ==\s*\n\s*{re.escape(want)}"
        check(re.search(pat, keccak_tests) is not None, f"formal/Tests/Keccak.lean missing/mismatched {n}-byte Keccak-256 KAT")


fast = "--fast" in sys.argv
if not fast:
    import leanda
    try:
        leanda.self_test()
    except Exception as exc:
        check(False, f"scripts/leanda.py self_test failed: {exc}")
    _check_lean_vectors(leanda)

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
if fast:
    print("ok: generated files are current and formal/ is the tree built last (--fast skipped leanda.py)")
else:
    print("ok: generated files are current, leanda.py matches formal/Tests/Vectors.lean and EIP-8479 tests, formal/ is the tree built last")
