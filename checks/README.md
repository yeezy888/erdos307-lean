# Verification record

The release includes checks of different scope. A Lean kernel replay covers the specified formal statement, including any assumptions it contains. A search log and an independent check of terminal cases play different roles. Read Appendix D in the [preprint](../paper/Ye_Tao_Erdos307_EN.pdf) before citing a bound as formalized.

## Lean and certificate tests

- [First full run of the base project](base-initial.log). This log begins with the inventory of the earlier 417-file working bundle. Its 191 Lean sources have the same digests as the release. The package now excludes obsolete renderers, older PDFs and upstream JSON copies. Use `base/verify_sources.py` for the current manifest.
- [Initial replay of 25 further modules](replay.log) and [revised Mark19](marked.log). The latter includes `E307.Mark19.Curved.margins`. A second [full replay](latest-lean.log) from the packaged sources passed all 25 modules including the revision. Run `bash latest/verify-lean.sh` to compile the released modules and perform fresh replay.
- [Negative controls](negative.log). Five changes in `power`, four in `general`, five in `layers`, six in `gates` and two in the primality and witness data failed as expected. Each deliberately changed target is built in isolation. Use `bash controls.sh` in the four respective subdirectories, and `bash negative-controls.sh` in `base`. The error messages in this log are intentional.
- The [bridge log](bridge.log) records the fresh replay of the standalone index proof, the 72 verified upstream modules and the fresh replay of `above1500`. The optional [upstream bridge](../base/bridge/) uses a fixed core and does not reprove the general lower bound. Its import procedure, versions and local compatibility edits are described in the [base guide](../base/README.md).

## Integer checks and external computations

| Log | Scope |
|---|---|
| [Data checks](data.log) | Independent checks of archived counts, coverage bookkeeping, arithmetic parameters, density constants and three graph witnesses |
| [65 high-tail intervals](segments.log) | Rebuilt using [a separate counter](../latest/src/check_large61.cpp). To compare every line run `bash latest/recount.sh`. |
| [Small sides](earlier.log) | Early Python and C++ calculations using `python3 -B small/recheck.py all`. All compared outputs matched. |
| [Three-prime side](plus213.log) | Two additional integer programs run from source to strengthen the bound to 213 |
| [Height data](level61.log) | Restored lists, regenerated cores and intervals, checked individual hits and consistency between the two thresholds |
| [Typesetting](render-test.txt) | Separate offline build of both TeX files and comparison of text, page rendering, links and label sets |

The original CPU and CUDA enumerations were not all repeated for this release. The detailed notes in [latest](../latest/README.md) and [base](../base/复核导航.md) describe the inputs, split points, cross-checks and limitations. An audit starting from stored outputs cannot alone establish completeness of the original search. Personal build paths have been removed from the logs.
