# Exact checks for conditional independence

Use Python 3.10 or later with its standard library. Run the commands in this directory, one at a time. There are no data downloads or input files. The two presentation examples import the included reduction_common.py, which defines multiplication, inverse, equation generation, evaluation and finite vector operations. Assertions are part of the tests. Each command should exit successfully.

| Command | Test and expected result |
| --- | --- |
| `python -I -B five.py` | Tests every listed disjoint premise on the five-state witness. The 216 premises include repeated instructions. The target fails. The histogram uses coefficients of 1 and the square root of five with denominator 1,000,000. |
| `python -I -B fields.py` | Tests the 52-attribute disjoint rule at five and the logical instructions before duplication at seven. The total weights in the power basis start with 250000 and 1882384, and all other coefficients vanish. Each target fails. |
| `python -I -B algebra.py` | Checks linear ranks and convolution for six primes, all products in the two- and three-letter symmetric groups, and three exhaustive slice counts. The exceptional multipliers are 2 and p minus 2. |
| `python -I -B squares.py` | Compares both square orientations on partial bijections to a separate enumeration by matchings and common vertex labels. It accepts 13327, 2176 and 32 assignments at ranks 0, 1 and 2. |
| `python -I -B paths.py` | Generates the two-path rule from the faces of a complex and a loop. Checks all 74224 and 74250 premises, including any marginal premise, plus 16 variants with stays or reversals. The occurrence maximum counts premises only. |
| `python -I -B replay.py` | Tests both path constructions on a circle. The two representations agree on 10811 and 10846 nonzero kernels. There are 74223 and 74250 conditional premises. The integer D is 2 to the power 27. |
| `python -I -B joint.py` | Builds every cell of a seven-variable fragment with alphabet size six. A cyclic shift on the last edge of the second branch is the only nonidentity edge permutation. It tests the density extension in isolation, without imposing graph squares. The control omitting corrections fails six of seven conditional tests. |
| `python -I -B semirings.py` | Compiles two presentations, with binary examples and ternary variants using a three-valued linear functional. All supported weights are one. Every premise passes and the target fails in each of the five tests. Checks the paths of bags for ten words and prints that the empty word gives the identity. |
| `python -I -B relations.py` | Verifies the regular binary construction and a second realization by conjugation. The target holds for the trivial word. Changing one output cell makes twelve listed dependencies fail, as intended. |
| `python -I -B contraction.py` | Tests the four-element operations and enumerates tables by marginal products. Among 65535 nonempty tables it finds 84 violations, including 60 with no zero entry. |

The symbols e and w are reserved in the presentation examples. The key w denotes the output symbol in Section 12. W is the column coding the pair (X,Y) in Section 14. Inverses have a trailing tilde. The examples use a and b as generator names. Repeated instructions are included in counts. For the nonabelian example the label on an input pair (x,y) is y times the inverse of the conjugate of x by the evaluated symbol. The same rule gives the other two labels. The program recovers the sets of permutations directly from those rows.

All decisions are exact. Large examples use projected tables or compressed column arrays. These tests illustrate finite instances. The field obstruction and the universal implication results require the mathematical proofs.
