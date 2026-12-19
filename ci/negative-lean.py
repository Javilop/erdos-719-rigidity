"""Check seventeen signatures and seventeen targeted changes with Lean."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

ci = Path(__file__).resolve().parent
formal = ci.parent / "formal"
positive = (ci / "positive.lean.in").read_text()
negative = (ci / "negative.lean.in").read_text()
edits = [
    ("book saving", "    Saves M F 2 :=\n  m.save_book g i n", "    Saves M F 3 :=\n  m.save_book g i n"),
    ("separation", "    Covers F C :=\n  m.paid l s", "    Covers C F :=\n  m.paid l s"),
    ("transfer target", "    ∃ V ∈ M, Arrow M F tip U V :=\n  m.open_arrow i k", "    ∃ V ∈ M, Arrow M F tip V U :=\n  m.open_arrow i k"),
    ("simultaneous transfers", "    Saves M F D.card :=\n  m.save_transfers s", "    Saves M F (D.card + 1) :=\n  m.save_transfers s"),
    ("two dual rows", "    (d : Dual M F U) (e : Dual M F V) (n : U ≠ V) : Saves M F 2 :=\n  m.two i j d e n", "    (d : Dual M F U) (e : Dual M F V) (n : U ≠ V) : Saves M F 3 :=\n  m.two i j d e n"),
    ("block lower bound", "    3 ≤ (within C S).card :=\n  lower_five s c h", "    4 ≤ (within C S).card :=\n  lower_five s c h"),
    ("blockers", "example (s : S.card = 5) (n : ¬T ⊆ S) : (blockers S T).card ≤ 2 :=\n  at_most_two s n", "example (s : S.card = 5) (n : ¬T ⊆ S) : (blockers S T).card ≤ 1 :=\n  at_most_two s n"),
    ("three marks", "    (i : V ∈ R) (j : Middle R G V) : Saves M F 1 :=\n  a.middle m s i j", "    (i : V ∈ R) (j : Middle R G V) : Saves M F 2 :=\n  a.middle m s i j"),
    ("exception", "    (z : Pure R G (R.erase V) tip) (q : Saves R G 1) : Saves M F 1 :=\n  a.except m j z q", "    (z : Pure R G (R.erase V) tip) (q : Saves R G 1) : Saves M F 2 :=\n  a.except m j z q"),
    ("separated tops", "    (z : Pure R G R tip) : Saves M F 2 :=\n  a.separated m s z", "    (z : Pure R G R tip) : Saves M F 3 :=\n  a.separated m s z"),
    ("weak rows", "example (m : Data M F) : weakRows F M = poor M F :=\n  m.literal", "example (m : Data M F) : weakRows F M = poor F M :=\n  m.literal"),
    ("cost formula", "      else 3 * M.card + (weakRows F M).card - 2) ∧\n    ((weakRows F M).card ≤ 1 → (Optimal F (3 * M.card) ↔ BlockFamily F M.card)) :=\n  rigidity u m", "      else 3 * M.card + (weakRows F M).card - 3) ∧\n    ((weakRows F M).card ≤ 1 → (Optimal F (3 * M.card) ↔ BlockFamily F M.card)) :=\n  rigidity u m"),
    ("block count", "    Optimal F (3 * M.card) ↔ BlockFamily F M.card :=\n  (rigidity u m).2 p", "    Optimal F (3 * M.card) ↔ BlockFamily F (M.card + 1) :=\n  (rigidity u m).2 p"),
    ("cover coefficient", "      C.card ≤ 3 * M.card :=\n  cover_at_most_two u m e", "      C.card ≤ 2 * M.card :=\n  cover_at_most_two u m e"),
    ("decomposition bound", "      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=\n  erdos_719_rigidity n H h p", "      D.card < Hypergraph.cliqueExtremalNumber n 3 4 :=\n  erdos_719_rigidity n H h p"),
    ("literal upstream bound", "          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=\n  erdos_719_restricted", "          D.card < Hypergraph.cliqueExtremalNumber n r (r + 1) :=\n  erdos_719_restricted"),
    ("packing restriction", "    (∃ M, Largest (simplices H 3) M ∧ (weakRows (simplices H 3) M).card ≤ 2) →\n    H.IsUniform 3 → ∃ D : Finset (Finset (Fin n)),\n      H.IsCompleteHypergraphDecomposition 3 D ∧\n        D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) :=\n  erdos_719_restricted 3 (by decide) n H rfl", "    (∃ M, Largest (simplices H 3) M ∧ (weakRows (simplices H 3) M).card ≤ 3) →\n    H.IsUniform 3 → ∃ D : Finset (Finset (Fin n)),\n      H.IsCompleteHypergraphDecomposition 3 D ∧\n        D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) :=\n  erdos_719_restricted 3 (by decide) n H rfl"),
]
want = positive
for label, a, b in edits:
    if want.count(a) != 1:
        raise ValueError(f"Signature changed for {label}.")
    want = want.replace(a, b)
if want != negative:
    raise ValueError("Unexpected edit in negative tests.")

with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Signature.lean"
    for txt, changed in [(positive, False), (negative, True)]:
        file.write_text(txt)
        args = ["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true",
                str(file.relative_to(formal))]
        test = sp.run(args, cwd=formal, text=True, capture_output=True)
        log = test.stdout + test.stderr
        if not changed:
            if test.returncode != 0 or log.strip():
                raise RuntimeError(log)
            print("Accepted seventeen unchanged signatures.", flush=True)
            continue
        if test.returncode != 1 or any(term in log.lower() for term in
                ["unknown module", "unknown identifier", "unexpected token",
                 "unexpected end", "invalid field", "maximum recursion",
                 "maximum number of heartbeats", "out of memory"]):
            raise RuntimeError(log)
        errors = re.findall(r"Signature.lean:(\d+):\d+: error: (.*)", log)
        if [int(n) for n, _ in errors] != [11, 16, 21, 26, 31, 36, 40, 45, 50, 55, 59, 66, 71, 77, 84, 93, 101]:
            raise RuntimeError(log)
        for (line, reason), (label, _, _) in zip(errors, edits):
            if "type mismatch" not in reason.lower():
                raise RuntimeError(log)
            print(f"Rejected edit to {label} at line {line}. {reason}", flush=True)
