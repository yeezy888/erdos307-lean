# Erdős problem 307 and two-cycles of the arithmetic derivative

**Zi Ye · Weiqi Tao**  
[Preprint DOI](https://doi.org/10.5281/zenodo.25437792) · [English PDF](paper/Ye_Tao_Erdos307_EN.pdf) · [中文论文](paper/Ye_Tao_Erdos307_ZH.pdf) · [中文说明](README_中文.md) · [Release v1.0.0](https://github.com/yeezy888/erdos307-lean/releases/tag/v1.0.0)

Can two finite sets of primes have reciprocal sums whose product is one? [Erdős problem 307](https://www.erdosproblems.com/307) **remains open**. Let $A$ and $B$ be the products on the two sides. Reduction to lowest terms gives the equivalent equations $A'=B$ and $B'=A$ for squarefree $A,B>1$, with the arithmetic derivative. In particular the prime sets are disjoint. Write $k$ for the total number of primes.

## Results and comparisons

For $A,B\le X$ we obtain $O_\varepsilon(X^{8/9+\varepsilon})$ ordered solutions, with no restriction on $k$. The proof keeps a divisibility condition inside the square sieve. It chooses between a whole prefix on the opposite side and a selected part of it. This gives a fixed saving in the exponent, improving on the subexponential factor in Phillips's C80. A separate Lean proof gives an explicit bound with exponent $47/48$ and a logarithmic factor.

| Necessary condition for a solution | Earlier comparison | In the preprint | Evidence |
|---|---|---|---|
| Largest prime | At least 577, Phillips C57 | At least **617** | External search and [120 terminal supports](latest/lean/Leaves613.lean) checked in Lean |
| Largest prime when $k=61$ | Above $10^8$, Bonfioli | Above $2\cdot10^9$ | External search and [48 terminal supports](latest/lean/Leaves2000000000.lean) checked in Lean |
| Smaller of $A,B$ | Above $5.89\cdot10^{58}$, Bonfioli | Above $9.35\cdot10^{62}$, with $AB>10^{126}$ | External searches using the published lower bound $k\ge61$ |
| Total $k$ if one side has three primes | At least 211, Bonfioli | 211 in Lean, **213** with further computation | [Formal result](base/Erdos307.lean) and [two integer checks](base/plus213/) |
| Upper bound on $AB$ when $k=61$ | Below $10^{567}$, Bonfioli | Below $10^{300}$ in Lean and $10^{259}$ with external search | [Height certificates](base/det61/) and [hit lists](data/) |

The comparison uses [Bonfioli's specified manuscript](https://github.com/ElVec1o/erdos307/blob/a46fe87854a8b3028597ba3ff012303edb48362b/paper/erdos307.tex), [Phillips's claims and notes](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/CLAIMS.md) and [Qiao's formalization and computations](https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12). We credit the continued-fraction comparison to Han Wang as recorded by Bonfioli. The table compares these versions and makes no priority claim.

The signed deletion theorem singles out at most one pair. For 61 primes, the smaller side can still have size **15 or 17 through 30**. Sections 9–15 study nonzero discrepancies, near returns with one or two exceptional primes, squarefree iterates, a density criterion and an exact edge sum with missing pairs. None of these constructions satisfies both equations of the original problem.

## Reproduction

Use Bash and Python 3.10 or later, with assertions enabled. Start at the repository root.

```sh
python3 -B verify.py
bash base/recheck.sh audit
bash latest/verify-data.sh
```

The first command verifies SHA-256 digests and inventories. The other commands run selected arithmetic and coverage checks on the archived data. Full searches and proof checking are separate.

```sh
(cd base && lake exe cache get)
bash base/recheck.sh all
bash latest/verify-lean.sh
```

Install elan for Lean and Mathlib v4.31.0. Allow time and memory for the height proofs. See [base](base/README.md) for individual targets, [latest](latest/README.md) for the 25 further modules and 12 audits, [small](small/README.md) for the early integer checks, [checks](checks/README.md) for run logs and [paper](paper/README.md) for typesetting. Appendix D identifies which conclusions rely on ordinary mathematical arguments or external computations. The Lean files establish their specific statements, including the finite selection lemma for $8/9$. Search coverage and the analytic estimates require independent review.

## Citation, contributions and licenses

Zi Ye and Weiqi Tao (2026). *Erdős problem 307 and two-cycles of the arithmetic derivative*, v1.0.0. [Zenodo](https://doi.org/10.5281/zenodo.25437792). Cite the [software release](CITATION.cff) as well when using this code.

The authors proposed the overall strategy and several key ideas. They used OpenAI Codex (GPT-6) for Lean formalization, verification and large-scale computations. Codex also assisted with literature searches, mathematical exploration, developing and checking parts of the proofs, writing, editing and translation. This preprint has not been peer reviewed.

Original code is under the [MIT License](LICENSE). The paper, research notes and original data are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Upstream work and external dependencies retain their own terms. See [sources and licenses](NOTICE.md).
