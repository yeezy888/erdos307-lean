# Formal proofs, certificates and finite searches

[中文复核导航](复核导航.md) · [Preprint](../paper/Ye_Tao_Erdos307_EN.pdf) · [Release checks](../checks/README.md)

This directory contains 191 Lean files. Some files are bundles of other modules and some contain generated tables. The file count has no interpretation as a theorem count. The December 16 technical notes retain their original numbering. Appendix D of the preprint gives the current crosswalk.

## Short checks

Run the following from `base/`. Use Bash and Python 3.10 or later with assertions enabled.

```sh
python3 -B verify_sources.py --require-manifest
python3 -B candidate41/generate41.py --check
bash recheck.sh audit
```

These commands check the source inventory, bundles, arithmetic diagnostics, some terminal conditions and an earlier height certificate. They do not run Lean or repeat the large sieves.

## Lean

The release uses Lean and Mathlib v4.31.0. Install elan, leave `SETUP` unset and run the following in `base/`. The package manifest pins Mathlib and its dependencies. Fetching them needs network access and disk space. The checks use isolated output directories because several subprojects have modules with identical names.

```sh
lake exe cache get
bash recheck.sh power joint main index
bash recheck.sh general layers gates start15 branches
bash recheck.sh height oldheight
```

An alternative is `bash recheck.sh all`, which includes the short diagnostics. If starting without the supplied Lake manifest, run `lake update` first. The `height` target is substantial. One build took about 39 minutes with a peak near 10 GB. Times and memory depend on the host. The scripts invoke Lean with `--trust=0` and use `leanchecker`. Several also replay with `--fresh`. To request fresh replay of the standalone index-41 proof, run `FRESH=1 bash recheck.sh index`.

| Target | Inspect here | Scope |
|---|---|---|
| `power` | [Power.lean](power/Power.lean) | Explicit exponent 47/48 with constants. The sharper 8/9 uses the paper and the [selection lemma](../latest/lean/Select9.lean). |
| `joint` | [Two.lean](joint/Two.lean) | Signed deletion of any pair. |
| `main` | [Erdos307.lean](Erdos307.lean) | Small sides, fixed supports, reductions and early height bounds. Several statements have external hypotheses. |
| `index` | [Index41.lean](Index41.lean) | Exclusion at the index-41 parameter, with no primality assumption on its 2,221-digit entry. |
| `height` | [Height300.lean](det61/Height300.lean) | Signed exclusions, 59-prime gap and the bound below 10^300 at 61 primes. |
| `branches`, `start15` | [11](high11/README.md), [13 and 14](high13/README.md), [15](high15/README.md), [16](high16/README.md) | The 15-side lower bound is formal. The exclusions for 11, 13, 14 and 16 also use external searches. |
| `general`, `layers`, `gates` | [General](general/README.md), [layers](layers/README.md), [gates](gates/README.md) | Slices, simultaneous square conditions and auxiliary estimates. |
| `oldheight` | [Earlier proof](cf61/) | A separate weaker certificate for comparison. |

For manual inspection see [the mathematical derivations](数学证明.md) and [the numerical methods](计算与复核.md). Files in `evidence/` document the earlier runs.

## External calculations

- `JOBS=1 bash plus213/check.sh` runs both integer programs for the extra exclusion with a three-prime side.
- `python3 -B level61/restore.py` and `bash level61/run.sh verify` reconstruct the two [hit lists](../data/) and check their entries. The claim below 10^259 requires complete search coverage in addition. The full run is separate.
- See the [command table](复核导航.md) for the long searches for 11, 13, 14 and 16. Use a fresh copy, a C++17 compiler with 128-bit integers, GMP and GMPXX. Keep assertions enabled.
- Run `bash negative-controls.sh` for intentional corruptions. The detailed height test in `det61/controls.sh` requires a successful `height` build first.

## Upstream material

The paper uses the published 61-prime lower bound of Bonfioli, formalized by [Yicheng Qiao](https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12). Qiao's project is not included here. The optional bridge to the particular `small_end` theorem checks only the two additional endpoints 1087 and 1471 together with that imported result for a fixed core. The resulting statement is [above1500](bridge/Above1500.lean).

```sh
python3 -B bridge/fetch.py
BRIDGE=1 bash recheck.sh main
```

The downloader checks the license and 72 original source files against [pinned hashes](bridge/upstream.sha256). For subsequent offline checks add `--offline`. The [compiler helper](bridge/compile_deps.py) uses the upstream portable `Region.lean` and edits only a build copy of `ECModuleChecks.lean`. At lines 442 and 459 it unfolds `addY`, `negAddY` and `addX` explicitly for the change from Mathlib 4.30 to 4.31. The theorem statements stay the same. See also [index-41 provenance](candidate41/ORIGIN.md) and its optional online comparison.
