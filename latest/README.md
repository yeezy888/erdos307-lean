# 专题笔记、有限搜索与解析结果

以下为 12 月 19 至 20 日研究的分项推导和复核入口。[合并修订稿](../paper/Ye_Tao_Erdos307_ZH.pdf) 给出本文最终陈述，笔记中的较早阈值和局部记号按各篇定义使用。部分推导由 Codex 在作者提出的框架下完成。解析论证仍待独立审阅。

[原题](https://www.erdosproblems.com/307)问能否取两个有限素数集 $P,Q$，使倒数和的乘积等于 1。令 $A,B$ 为两侧各自的素数乘积。**存在性仍未解决。** 若有解，两侧互不相交，且 $A'=B$、$B'=A$，这里 $n'=\sum_{p\mid n}n/p$ 只用于无平方因子整数。

| 结论 | 适用范围 | 证据 |
|---|---|---|
| 最大素数至少 617 | 任意项数 | [搜索原理及覆盖](notes/任意项数的素数上界搜索.md)，[120 个末端集合的 Lean 定理](lean/Leaves613.lean) |
| $AB>10^{126}$，两侧乘积各大于 $9.35\cdot10^{62}$ | 任意项数，引用已公开的 61 素数下界 | [新下界与复核](notes/乘积超过十的126次方.md)、[相邻切分](notes/乘积超过十的125次方.md)、[此前两个档位](notes/乘积下界.md) |
| 最大素数超过 20 亿 | 恰有 61 项 | [分离一至两枚大素数](notes/六十一项的最大素数.md)，[48 个末端集合](lean/Leaves2000000000.lean) |
| $n''/n$ 在 1 附近概率的二分法 | 先取自然密度，再缩小邻域。有解为对数阶，无解至多为幂次阶 | [极限常数和单边界](notes/二次算术导数在一附近的分布.md)、[同时缩小误差的有限样本判据](notes/同时缩小误差的二周期判据.md)、[改进到接近二分之一次幂](notes/精确子集之外的双边估计.md)、[有限样本的严格上方判据扩大到 $\eta<557/2128$](notes/两枚平移素数与超过平方根的分布.md)，引用下一行证明中的尾部估计 |
| $S(X)=cX+\kappa X/\sqrt{\log X}+O_\varepsilon(X/\log^{3/4-\varepsilon} X)$ | $n,n'$ 均无平方因子，$c\approx0.42825,\ \kappa>0$ | [密度与次项](notes/相邻无平方因子的密度与次项.md)，解析证明草稿 |
| $A'=B$，$B'=A$ 的逐素数条件只在一两枚素数上失败 | 任意固定无平方因子 $b>1$，两种误差方向各无穷多例 | [精确第一步与至多两个例外素数](notes/精确第一步与至多两个例外素数.md)、[将第二步的相对误差压到 $A^{-1/80}$ 以内](notes/精确第一步的八十分之一次幂节省.md)，解析证明草稿 |
| $C(X)\ll_\varepsilon X^{8/9+\varepsilon}$ | $A,B\le X$ 的有序解数 | 先读[联合平均稿](notes/平方筛的联合平均.md)第 1 至 4 节，再读[尾段改进](notes/尾段因子与计数改进.md)，[两种约束](notes/实数逼近与同余同时使用.md)，然后读[保留整除关系](notes/保留整除关系的平方筛.md)及[前缀的两种取法与新上界](notes/前缀的两种取法与九分之八上界.md) |
| $\#\{n\le X:n\text{ 的算术导数为素数}\}\ll X/\log X$，无平方因子的两素因子以内情形给出同阶下界 | 只研究第一步，尚未分开素数和两素数之积 | [素数上界与下界](notes/算术导数的素数上界和两素因子下界.md) |
| 连续三项 $n,n',n''$ 均无平方因子的整数有正下密度 | 也可要求 $0<n''<\varepsilon n$，其中 $\varepsilon>0$ 任取 | [两次导数的二阶矩方法](notes/连续三项无平方因子的正下密度.md)，依赖密度稿的大平方尾界 |
| $A'=B$，$0<\lvert B'-A\rvert<A^{9/10}$，且 $\gcd(B,B'-A)$ 含大于 $A^{1/10}$ 的素因子 | 可另外预先指定一组固定的通过素数，容许一至八枚例外，两种符号均有无穷多例 | [让回返误差带有大素因子](notes/让回返误差带有大素因子.md)，[恒等式和参数检查](lean/Mark19.lean) |
| $0<\pm(AB-A'B')\le (AB)^{0.394+\varepsilon}$ | 任意固定无平方因子 $B>1$，两侧符号分别有无穷多例。固定 $B$ 不能令 $A$ 无界而达到等号 | [配对曲线、短区间与十二次矩](notes/用弯曲的配对曲线缩小缺口.md)，[指数核验](lean/Gap19.lean) |
| $A'=B$，只有一两枚例外，且 $\gcd(B,B'-A)$ 可含一枚大于 $A^{1/155}$ 的素数 | 大素数情形相对误差小于 $A^{-1/155}$，只指定固定素数时小于 $A^{-1/50}$ | [把两个条件合在一起](notes/把大素因子和两枚例外合在一起.md)，[有理数计算](evidence/chen50.log) |
| 两侧等势，删去 $(1+o(1))n$ 对后严格等于 1 | $n$ 为总顶点数。几乎每个点恰缺两条边，完整乘积的超额为 $n^{-1/2+o(1)}$。缺边未清零 | [构造及 78、84、6000 点证书](notes/几乎每个素数只缺两个配对.md)、[两个较小例子的 Lean 检查](lean/Witness19.lean) |

第二行的最新下界同时使用第一行和第三行。第三行仅用到第二行早期 $10^{123}$ 档中的 61 项部分。C++ 枚举的完备性没有通过 Lean。第四行是等价判据，尚未判明哪一种情况实际发生。第五行只算通过第一步的数量。第六行是一个刻意控制非零误差的逼近定理。第七行是解析证明草稿，计算实验不是它的前提，此前 $12/13$ 推导中的有限选取引理和后续 $11/12$、$9/10$ 的数值分情况和 $8/9$ 的完整有限分组定理均已用 Lean 核验，整篇仍待独立复核。先前的 $47/48$ 界在旧工程中单独证明，见 [base/power](../base/power/README.md)。第九行给出三项的下界，尚未得到所猜测的密度常数。第十行与第六行的权衡不同。第十二行利用第十一行的新逼近，在缩小指数后同时保证大素因子与至多两枚例外。第十三行是第 306 题与第 307 题之间的构造，极限结论还需独立审阅。这里没有对新推导作首创性或人工审核声明。

## 复核

在本目录中逐条运行。需要 Python 3.10 以上和标准库，保留断言。日志复核不会重新执行大规模搜索。

```sh
python3 -B src/certificate.py
python3 -B src/audit_volume.py --lower 0 123 'z123*_*_*.log' 'zlow123_*_*.log'
python3 -B src/audit_volume.py --lower 0 124
python3 -B src/audit_pair.py
python3 -B src/wide61.py evidence/w125.log
python3 -B src/audit_frontier.py
python3 -B src/audit126.py
python3 -B src/chen_constants.py
python3 -B src/chen80.py
python3 -B src/chen50.py
python3 -B src/density_check.py
python3 -B src/verify_graph.py
```

- `evidence/` 中记录了运行参数、分片边界、终点、对照实验和各条最后的整数证据。各份搜索笔记说明了不同日志可采信的部分。
- `src/` 中含 CPU 和 CUDA 代码。用 CPU 即可复核证据。重新做完整搜索需另行安排资源。
- `lean/` 是本轮独立可编译的定理模块。使用 Lean 与 Mathlib v4.31.0。若已按[说明](../base/README.md)在 `base/` 安装依赖，在本目录运行 `bash verify-lean.sh` 即可。另可单独在 `latest/` 使用以下 Lake 命令。

```sh
lake update
lake exe cache get
lake build Night307
for module in Weights19 Select19 Weights13 Numeric13 Select13 Core19 Terminal19 Leaves601 Leaves613 Leaves2000000000 Range12 SquareTail19 Frontier19 Half19 Kloosterman19 Range10 Triple19 Mark19 Gap19 Weights9 Slices9 Margins9 Select9 Graph19 Witness19
do
  lake env leanchecker --fresh "$module" || exit 1
done
```

直接编译与内核重放的日志在 [Lean.log](evidence/Lean.log) 、[Tail13.log](evidence/Tail13.log) 和 [Pair61.log](evidence/Pair61.log) 以及 [Range12.log](evidence/Range12.log)、[SquareTail19Replay.log](evidence/SquareTail19Replay.log)、[Frontier19Replay.log](evidence/Frontier19Replay.log)、[Half19Replay.log](evidence/Half19Replay.log)、[Kloosterman19Replay.log](evidence/Kloosterman19Replay.log)、[Range10Replay.log](evidence/Range10Replay.log)、[Triple19Replay.log](evidence/Triple19Replay.log)、[Mark19Replay.log](evidence/Mark19Replay.log)、[Gap19Replay.log](evidence/Gap19Replay.log)、[Select9Replay.log](evidence/Select9Replay.log)、[Graph19Replay.log](evidence/Graph19Replay.log)。`#print axioms` 的结果只对其中点名的声明有效。本版 `Mark19.lean` 增补 `Curved.margins`，第 10 节把允许至多八枚例外时的 1/10 提高到 0.103。当前版本的重放记录见[发布检查](../checks/)。`SHA256SUMS` 供核对本目录，Mac 可运行 `shasum -a 256 -c SHA256SUMS`。
