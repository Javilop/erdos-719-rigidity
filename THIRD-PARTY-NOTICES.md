# Sources

The independent cover checks use the Python standard library.

The [article](paper.pdf) credits the question of Erdős and Sauer, the covering conjecture of Aharoni and Zerbib, the private replacements of C. Davis and contributors, and the author's prior work. The selection lemma is from the author's [single-replacement paper](https://github.com/Javilop/erdos-719-single-replacements/blob/b705824bd5c0db395b4b46728a6eb608235197f3/paper.pdf). Several routines for covers and tests adapt the author's MIT-licensed [double-insertion code](https://github.com/Javilop/erdos-719-double-insertions/tree/046ea035ee5aa1128362828fa60ff4b5984aa75f/checks).

The article uses TeX Gyre Pagella text and math fonts. The source can be typeset with Tectonic. The generated PDF is included.

The new proofs are in the Rig modules. The Lean project and verification scripts adapt Javi Lopez's MIT-licensed work in the following repositories.

- [Four incidences](https://github.com/Javilop/erdos-719-four-incidences/tree/ba9a70e014eb90aaa7f49e9e3a9a66c57e241608) for the build, workflow and formal checks.
- [Twenty-three](https://github.com/Javilop/erdos-719-twenty-three/tree/1cdd2979f1fab9fd198f8cba680d5607010e5f8e) for the common packing and decomposition framework.
- [Two private replacements](https://github.com/Javilop/erdos-719-two-replacements/tree/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa) for the Or modules and exchanges.
- [Single private replacements](https://github.com/Javilop/erdos-719-single-replacements/tree/b705824bd5c0db395b4b46728a6eb608235197f3) for the One modules.
- [Packing products](https://github.com/Javilop/erdos-719-packing-products/tree/fa2c0614df20f3042b5dc9b4ee314b355a25a08b) for Regions.

The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.
