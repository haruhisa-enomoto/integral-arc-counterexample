# Finite comparison data

The proof of Proposition 3.9 compares the two composites of the successor
and predecessor with the diagonal. Each comparison needs labels on 121
generators. Some labels involve auxiliary letters whose differentials or
values are specified by a sequence of steps. The two sequences are called
ladders. See the [construction](../../docs/proofs/proof-route.md).

## Repeat the calculation

The starting data in `IntegralARC/Tables/Data/` are
`psLab.json`, `psLadder.json`, `spLab.json` and `spLadder.json`.
The kernel checks the equations these data must satisfy. No search for
labels or ladders is needed for verification.

For the ten longest equations the proof also supplies the normal forms of
consecutive groups of terms. [RegeneratePieces.lean](../RegeneratePieces.lean)
constructs the unsplit equations from the two comparisons, divides each
into consecutive pieces and applies the same reduction and collection
functions as the proof. It imports none of the four files it checks.

Run the following from the project root on Linux with a sufficiently
large stack. These commands leave the supplied tables in place.

```sh
lake build IntegralARC.Kernel.LadderSplit IntegralARC.Tables.PSLabOK IntegralARC.Tables.SPLabOK
ulimit -s 262144
lake env lean -s65536 scripts/RegeneratePieces.lean
```

| Output | Equations | Terms per full piece | Pieces |
| --- | --- | ---: | ---: |
| `psPieces.json` | labels 112, 113, 115 | 1500 | 17 |
| `psPieces2.json` | step 185, entry 16 | 1500 | 12 |
| `spPieces.json` | step 29, two entries, and label 112 | 2000 | 23 |
| `spPieces2.json` | labels 111, 113, 115 | 2000 | 25 |

The default run compares each output byte for byte. To inspect a single
file, set `PIECE_FILE` to its stem. Set `PIECE_OUTPUT` to an existing
directory to write a fresh copy there.

```sh
out=$(mktemp -d)
PIECE_FILE=psPieces PIECE_OUTPUT="$out" lake env lean -s65536 scripts/RegeneratePieces.lean
cmp "$out/psPieces.json" IntegralARC/Tables/Data/psPieces.json
```

This extra calculation checks reproducibility. The library separately
proves the correctness of each piece and of their sum. If changing the
JSON inputs, use a fresh package build directory. Lake can reuse old
artifacts when only an embedded JSON file changes.

## Historical Python programs

The Python files here document how the witnesses were found. They are
incomplete as a standalone generator. In particular the search used
working files such as `base.pkl`, `ka_last.pkl`, `ptest.pkl` and `all.pkl`,
additional Python modules, and earlier tables including `U.json` and
`V.json`. The old `pieces.py` also took intermediate tables and unsplit
polynomials as inputs. The Lean command above replaces that step.

Three historical export paths now point to the working directory. These
programs expect the layout of the original experiment, read pickled
objects and may overwrite working files. Only use them in a disposable
directory with trusted inputs. Neither the build nor any of the checks
calls them.
