# Rigidity and two weak rows in triple covers

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Lean 4](LEAN.md) · [Reproduce the checks](checks/README.md) · [GitHub Actions](https://github.com/Javilop/erdos-719-rigidity/actions/workflows/verify.yml)

Fix a maximum packing of four-element sets in which no two sets share a triple. Let its size be m. A member of the family outside the packing is private if it shares a triple with just one packed set. Write p for the number of packed sets with at most one private member each.

The minimum number of triples covering the whole family is at most 3m when p = 0 and at most 3m + p − 2 when p ≥ 1. Thus the factor three holds whenever p ≤ 2. When p ≤ 1, equality with 3m occurs precisely for complete five-point blocks on supports which meet pairwise in at most two points.

## What changes

The earlier [two-replacement bound](https://github.com/Javilop/erdos-719-two-replacements/tree/01b4d012cbb1bac2886cdc617f5d31caaa56d991) gave 3m + p. In the new proof, the cost of a triple can be transferred to a second packed set. The separation argument in Sections 6–8 permits two such savings. Section 10 protects a saving by choosing which triple to leave out at a weak row.

For the tetrahedra of a triple system this proves the decomposition bound in [Erdős Problem 719](https://www.erdosproblems.com/719) under the stated packing condition. This is a partial result.

## Verification

The [Lean 4 supplement](LEAN.md) proves Theorem 1, including the equality classification, and the rank-three application under the packing condition. The [main declarations](formal/RigPaper.lean) use the actual private-member lists of the packing. The [comparison with Formal Conjectures](formal/RigBridge.lean) retains the rank and packing restrictions. The [audit](formal/Audit.lean) includes the choice arguments from [Single private replacements for four-sets](https://github.com/Javilop/erdos-719-single-replacements/tree/b705824bd5c0db395b4b46728a6eb608235197f3).

The Python checks exercise the construction and check the covers independently. Run the following from the repository root.

```sh
python3 -B checks/verify.py
```

All files other than the manifest are recorded in [SHA256SUMS](SHA256SUMS).

## Credits and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex for mathematics, searches, programming, formalization, tests and preparation and revision of the text. See [sources](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff), [MIT for code](LICENSE) and [CC BY 4.0 for text and data](LICENSE-DATA).
