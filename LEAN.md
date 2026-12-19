# Rigidity and two weak rows in Lean 4

The [article](paper.pdf) concerns a finite family F of four-element sets. A packing M consists of members of F, no two of which contain the same triple. Fix any packing of largest size m. A member of F outside M is private to a row of M if it shares a triple with just that row. A weak row has at most one private member. Write p for the number of weak rows.

## The statements

Import `RigBridge` and use `#print` in the namespace `Sauer.Rigidity`.

- [RigLiteral](formal/RigLiteral.lean) defines `Largest`, `replacements` and `weakRows` using triples contained in two sets. The equivalences `shares_iff`, `largest_iff` and `Data.literal` connect these definitions to the internal packing and private-member predicates.
- [RigPaper](formal/RigPaper.lean) states Theorem 1 as `rigidity`. Every such M gives a cover of F by at most 3m triples when p = 0 and by at most 3m + p − 2 triples when p is positive. For p ≤ 1 the minimum is 3m exactly when F consists of m complete five-point blocks with pairwise support intersections of size at most two. The proposition `Optimal` asserts existence of a cover at the stated cost and a lower bound for every cover. [RigBlocks](formal/RigBlocks.lean) spells out the equality case as `BlockFamily`.
- The same module gives `cover_at_most_two`. It expands the cover conclusion for p ≤ 2 into its three requirements on the sizes of the covering sets, coverage of every member of F and the bound of 3m triples.
- The application in Section 13 is `erdos_719_rigidity`. Take a triple system H on n labelled points. If the family of its tetrahedra admits a maximum packing with at most two weak rows, H has a decomposition into individual edges and tetrahedra with at most the extremal number of edges in a tetrahedron-free triple system on n points.
- [RigBridge](formal/RigBridge.lean) gives `erdos_719_restricted` with the quantifiers and conclusion from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean). It adds two hypotheses, rank three and the existence of the stated packing. Both are part of the scope of this application. The [comparison script](ci/upstream.py) checks five upstream definitions verbatim and the statement with precisely these hypotheses inserted, normalizing whitespace in the latter comparison.

## Proof map

The [audit list](formal/Audit.lean) names the results in dependency order. A saving of k means that a cover C satisfies |C| + k ≤ 3m. In particular a saving of one gives a strict inequality.

- [RigBoundary](formal/RigBoundary.lean) proves `Data.weak`. One can remove the neighbourhoods of all but one weak row, keep the same private-member lists at the other rows, and pay four triples per removed row when restoring those neighbourhoods.
- [OneSelection](formal/OneSelection.lean) and [OneMixed](formal/OneMixed.lean) contain the choice argument used in the proof. [RigBooks](formal/RigBooks.lean) and [RigBookPay](formal/RigBookPay.lean) treat a row with at least two private members and only one marked point.
- [RigSeparation](formal/RigSeparation.lean), [RigTransfer](formal/RigTransfer.lean) and [RigTwo](formal/RigTwo.lean) prove the separation and transfer arguments, including Lemmas 2 and 3 and Corollary 4. Their statements are `Tops.paid`, `Tops.save_transfers` and `Tops.two`. Each request names a triple at another row. The count at the receiving row uses distinct requested triples.
- [RigEquality](formal/RigEquality.lean) establishes the all-rich case in `Data.rich` and the lower bound in `BlockFamily.cost`. The latter sums the costs on different five-point supports, using their intersection restriction to keep these contributions disjoint.
- For one weak row, `Residue.middle`, `Residue.except` and `Residue.separated` give the protected saving and the support arguments in Sections 10–12. They feed into `Data.singleton` in [RigBoundary](formal/RigBoundary.lean).
- [Decomposition](formal/Decomposition.lean) constructs the decomposition from the packing and bounds the size of the uncovered triple system after deleting the covering triples. The proof uses no enumeration.

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 with Git, curl and Python 3.10 or later. The dependency fetch checks out the precise revisions in the manifest and expects a fresh package directory. The [workflow](.github/workflows/verify.yml) installs Lean on Ubuntu using the pinned helper in `ci`. With the same toolchain available locally, run the following from the repository root.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
python3 -B checks/verify.py
```

On macOS, `shasum -a 256 -c SHA256SUMS` performs the hash check. For offline statement comparison, `python3 -B ci/upstream.py --source-dir DIR` reads the pinned upstream copies of `719.lean` and `Finite.lean` in DIR and checks their digests.

There are 98 local Lean files including the audit. The axiom check requires exactly 372 individual reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The [signature tests](ci/negative-lean.py) first compile seventeen unchanged uses of the theorems and then require a type mismatch for each of seventeen targeted edits. A rejection shows that the original proof term fails to establish the edited statement. It does not by itself refute that statement.

The [Python checks](checks/README.md) independently test the cover construction and include their own fourteen negative controls. The formal proof does not assume any output of those checks.
