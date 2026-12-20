# Sources, credit and scope of licensing

© 2026 Zi Ye and Weiqi Tao. For the authors' mathematical results cite [the preprint](https://doi.org/10.5281/zenodo.25437792). The paper's acknowledgements and author contributions also apply to this release.

- The original Lean, Python, C++, CUDA and shell programs in this repository are released under the [MIT License](LICENSE).
- The preprint, its LaTeX sources, the authors' mathematical notes and original numerical data are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Cite the authors, title, version and DOI, link the license and identify modifications.
- This license statement applies to the authors' contributions. It confers no rights over the cited works, external tools or dependencies. Code downloaded into a build directory retains its upstream terms. The package manifests describe dependencies. No Mathlib installation, Lean binaries or third-party code archive is bundled.

## Specific attributions

The starting question is [Erdős problem 307](https://www.erdosproblems.com/307). The paper credits earlier arguments and formulation steps, including the disjointness and size observations on MathOverflow and the continued-fraction method of Han Wang as recorded by Bonfioli.

| Source | Role in this release |
|---|---|
| [Vico Bonfioli](https://github.com/ElVec1o/erdos307/blob/a46fe87854a8b3028597ba3ff012303edb48362b/paper/erdos307.tex) | The 61-prime barrier, character conditions, derivative formulation and several reference thresholds |
| [D. Phillips](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/CLAIMS.md) | Divisor windows, counts, gap benchmarks and questions about squarefree derivatives |
| [Yicheng Qiao](https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12) | Formalization of earlier bounds, branching strategies, a fixed-core theorem and the numerical index-41 construction |

The [optional bridge](base/bridge/) downloads a verified subset of Qiao's project on request. The [index-41 parameters](base/candidate41/ORIGIN.md) identify Qiao's numerical example. The exclusion of a matching side in this release does not require an ECPP verification of the 2,221-digit entry. The external arithmetic inputs are credited to their source. The bibliography in [the paper](paper/Ye_Tao_Erdos307_EN.pdf) gives the analytic references and precise versions used in the comparison.
