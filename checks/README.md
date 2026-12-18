# Checking the cover construction

Run `python3 -B checks/verify.py` from the repository root with Python 3.10 or later. No third-party packages are needed. The replay compares two executions of [controls.py](controls.py) to the [archived record](counts.txt).

## Construct a cover

In this directory, import `cover` from [construct.py](construct.py). Pass the family and one maximum packing as iterables of four-element sets of integers. The result is a set of triples. The routine checks the packing for repeated triples and checks the cover by inclusion and cost. Maximum cardinality is an input hypothesis.

[Basic operations](basics.py) include the contact index, supports and prescriptions. [Transfers](transfer.py) implements the saving rules. In the reciprocal example of Section 12 the construction buys four faces, even though twice three would be allowed.

## Tests

- Six points, every nonempty family with the given normalized maximum packing. The complement pairs in such a packing are disjoint.
- Two given packed sets on eight points, with intersection size zero, one or two. Their private members on either side must touch pairwise. The script generates every such list as a clique and adds each subset of the common neighbors. It tests maximum cardinality directly.
- Additional lists with two or more marks, fixed examples and randomly sampled families on seven to twelve points.
- Whenever all rows are rich, a separate minimization branches on a member still to be covered and tries each of its four faces. The test compares the exact optimum with the block characterization.
- The script exercises all 45 unordered pairs of different triples on five points as prescriptions. It also checks that fourteen malformed inputs or invalid cover records are rejected.

The counts include repetitions. The tests illustrate the proof and serve as implementation checks.
