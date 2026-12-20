# Erdős 第 307 题中的素数倒数和与算术导数二周期

**叶梓 · 陶纬奇**  
[预印本 DOI](https://doi.org/10.5281/zenodo.25437792) · [中文全文](paper/Ye_Tao_Erdos307_ZH.pdf) · [英文全文](paper/Ye_Tao_Erdos307_EN.pdf) · [English](README.md) · [下载 v1.0.0](https://github.com/yeezy888/erdos307-lean/releases/tag/v1.0.0)

[原题](https://www.erdosproblems.com/307)问，能否找到两个有限素数集，使它们的倒数和相乘恰好等于 1？**存在性仍然未决。** 记两侧素数的乘积为 $A,B$。因为素数倒数和通分后已经既约，所以原题等价于寻找两个大于 1 的无平方因子整数，使 $A'=B$ 且 $B'=A$。这里的撇号表示算术导数。两侧必不相交，记总项数为 $k$。

## 推进了什么

**不限制素数的个数，也能给解数一个固定的幂次节省。** 当 $A,B\le X$ 时，有序解数为 $O_\varepsilon(X^{8/9+\varepsilon})$。此前 Phillips 的 C80 给出一个随 $X$ 增大而趋于零的指数节省。本文在平方筛中保留一条整除关系，并在对侧前缀的两种选取方式之间切换。第 2 至 4 节给出证明。另有显式的 $47/48$ 次幂乘对数因子的界，已独立用 Lean 证明。

| 解必须满足的条件 | 比较版本 | 本文 | 核验范围 |
|---|---|---|---|
| 最大素数 | Phillips C57 的 577 | 至少 **617** | 外部搜索及 [120 个末端集合的 Lean 检验](latest/lean/Leaves613.lean) |
| 61 项时的最大素数 | Bonfioli 的 $>10^8$ | **超过 20 亿** | 外部搜索及 [48 个末端集合的 Lean 检验](latest/lean/Leaves2000000000.lean) |
| $A,B$ 中较小者 | Bonfioli 的 $>5.89\cdot10^{58}$ | $>9.35\cdot10^{62}$，并有 $AB>10^{126}$ | 使用已有的 $k\ge61$ 以及外部搜索 |
| 一侧有三枚素数时的总项数 | Bonfioli 的 211 | Lean 得到 211，外部计算推进到 **213** | [形式化](base/Erdos307.lean)与[两套整数程序](base/plus213/) |
| 61 项时的总乘积上界 | Bonfioli 的 $<10^{567}$ | Lean 得到 $<10^{300}$，另有 $<10^{259}$ | [高度证书](base/det61/)与[外部搜索清单](data/) |

对照的版本见 [Bonfioli 文稿](https://github.com/ElVec1o/erdos307/blob/a46fe87854a8b3028597ba3ff012303edb48362b/paper/erdos307.tex)、[Phillips 的研究记录](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/CLAIMS.md)和 [Qiao 的形式化与有限计算](https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12)。小集合的连分数比较源自 Bonfioli 所载 Han Wang 的论证。比较仅针对列出的公开版本，不作优先权声明。

删项定理证明，若删去任意两枚素数后还满足指定的带符号同余式，则只能删去两侧各自的一枚，而且它们是全体中最大的两枚。61 项时该同余情形已排除。一般的 61 项情形仍须处理较小侧为 **15 项或 17 至 30 项** 的分组。

第 9 至 15 节还讨论了非零整数差、第一步精确而回返只剩一两枚例外素数的构造、连续无平方因子的密度、在 1 附近的分布判据，以及删去部分配对后边权和严格为 1 的图。逼近构造仍有非零误差，图的构造仍缺边。

## 怎样复核

在仓库根目录用 Bash 和 Python 3.10 以上版本运行。保留断言。

```sh
python3 -B verify.py
bash base/recheck.sh audit
bash latest/verify-data.sh
```

第一步核对文件散列及源码清单。后两步复核部分数学条件和已有计算数据。若要运行 Lean 检验，请安装 elan，并预留磁盘空间和内存。

```sh
(cd base && lake exe cache get)
bash base/recheck.sh all
bash latest/verify-lean.sh
```

- [早期项目的核验入口](base/复核导航.md)包括高度、删项、计数和各种小集合约束，使用 Lean 与 Mathlib v4.31.0。
- [专题笔记及最新结果](latest/README.md)包括 25 个模块、12 项数据检查和各阶段的证据。
- [小集合](small/README.md)保留四枚、五枚素数分支的详细推导与整数程序。
- [本版复核日志](checks/README.md)和论文附录 D 列明核验边界。完整解析证明及大规模搜索的覆盖性仍需单独审阅。
- [论文源文件](paper/README.md)可各自独立编译。

## 署名与许可

主体思路及若干关键想法由叶梓、陶纬奇提出。两位作者使用 OpenAI Codex（GPT-6）编写和核验 Lean 证明，设计、实现并运行大规模计算。Codex 还协助文献检索、数学探索、部分证明的推导和检查，以及起草、修订和翻译。本文是尚未经过同行评议的预印本。

原创程序采用 [MIT 许可](LICENSE)。论文、专题笔记和自有数据采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。上游工作与依赖沿用原条款。详见[来源说明](NOTICE.md)。
