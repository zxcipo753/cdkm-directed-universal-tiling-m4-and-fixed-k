# Universal Tournament Tilings in Directed Graphs

**Peiwei Wu** · [ORCID](https://orcid.org/0009-0008-3096-1669)  
**Qian Peng** · [ORCID](https://orcid.org/0009-0009-2486-2485) · [Corresponding author](mailto:qianpeng@student.unimelb.edu.au)

A universal tiling partitions a digraph into equal parts, each containing every tournament of its order. Let $G$ be a loopless digraph on $km$ vertices with at most one arc per ordered pair, minimum total degree at least $2km-2k-1$ and $m\ne3$. Opposite arcs may coexist.

- For $m=4$ or $k\le2$, a single partition works for every orientation of the single arcs. The four-vertex algorithm also yields an equitable partition into $k$ induced simple linear forests for every standard multigraph of order at most $4k$ and maximum degree at most $2k-1$.
- For $k\ge3$, put $d=2k$ and $A=2d^{45}$. A universal tiling exists for $m\ge12A+(2A)^{3\lceil\log_2 A\rceil}$. This is a quasipolynomial bound in $k$.
- In the multigraph of missing arcs, delete all double $k$-cliques and single $2k$-cliques. If zero or at least $d^{46}$ vertices remain, the partition can again be chosen independently of the directions. Every counterexample contains an induced counterexample with the same $k$ and $5\le m'<26(2k)^{45}$.

## Files

| File | Contents |
| --- | --- |
| [main.pdf](main.pdf) | Manuscript with the four theorems and their proofs |
| [main.tex](main.tex) | Self-contained LaTeX source and bibliography |
| [verify_cdkm_universal_tiling.py](verify_cdkm_universal_tiling.py) | Standalone finite checks and the recursive four-vertex construction |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Preprint metadata |
| [LICENSE](LICENSE) | MIT license |

## Build and verify

Run from this directory with Tectonic and Python 3.8 or later. The verifier is deterministic, uses the Python standard library and performs integer and rational arithmetic in one process.

```sh
tectonic main.tex
OMP_NUM_THREADS=1 python3 -W error -I -B verify_cdkm_universal_tiling.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_cdkm_universal_tiling.py
```

To compare complete outputs in a POSIX shell, use temporary files.

```sh
set -eu
out=$(mktemp -d)
trap 'rm -f "$out/plain" "$out/optimized" && rmdir "$out"' EXIT
OMP_NUM_THREADS=1 python3 -W error -I -B verify_cdkm_universal_tiling.py > "$out/plain"
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_cdkm_universal_tiling.py > "$out/optimized"
cmp "$out/plain" "$out/optimized"
tail -n 1 "$out/plain" | grep -x PASS
```

## Scope of the checks

The general proofs are analytic. The script enumerates the fixed-direction obstructions through order five and tests the constructions and estimates on finite families.

| Family | Coverage |
| --- | --- |
| Lemma 6 | 16,517 comparisons of the two containments, one for each of the 4,165 labeled digraphs through order four paired with each tournament type of the same order. The aggregate universality census is checked separately |
| Robustness | All weighted four- and five-sets and the transitive-triple split of all 32,768 six-vertex tournaments |
| Cuts and partitions | 823, 2,083 and 296 retained cut and critical-set choices for the three residue splits, 2,284 circulant vectors, 400 deterministic samples, 385 recursive instances, 119 padding tests, and remainder inequalities through $a,b=80$ |
| Bisections | 3, 22, 187, 1,953 and 23,675 maximal subcubic outputs at even orders 4 through 12. The generator covers the cases up to relabeling and may repeat isomorphism types |
| Forests | 28 and 236 representative neighborhoods for $k=3,4$, and all 25,110 greedy outcomes on 636 four-vertex multigraphs with $k=3$ and no initial sets |
| Sparse classes | 131,392 extensions including 109,594 blocked insertions, 26,625 joint insertion tests and 45,654 priority estimates |
| Restoration and embedding | 8,465 prohibition vectors, 144 constructed tree embeddings, and numerical checks for influence, coupling, recursion and degree bounds |

The script rejects 37 negative controls of 31 types. For $G=T=S$, a source joined to a directed triangle, reversing the missing arcs recovers $S$. The unreversed pattern has a sink and fails to embed in $S$. The aggregate census alone cannot distinguish these patterns. Other controls cover invalid inputs and partitions, a doubled edge, an incorrect degree subtraction, Wang's example, the Petersen graph and a failed priority estimate. Both commands produce byte-identical output ending in `PASS`.

## Citation and license

Peiwei Wu and Qian Peng. [*Universal Tournament Tilings in Directed Graphs*](main.pdf). Preprint, December 12, 2026. [Repository](https://github.com/zxcipo753/cdkm-directed-universal-tiling-m4-and-fixed-k).

Released under the [MIT License](LICENSE). Copyright (c) 2026 Peiwei Wu and Qian Peng.
