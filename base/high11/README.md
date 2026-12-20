> **分阶段记录**　这份说明只记录当时的分组。结合其余计算与所引上游结果，61 项解较小侧目前尚未排除 15 项和 17 至 30 项。见 [复核导航](../复核导航.md)。

# 61 项时排除 11 对 50 的分法

2026 年 12 月 16 日，本地研究记录。目标是 [Erdős 第 307 题](https://www.erdosproblems.com/307) 本身。

**计算结论。** 不存在两个有限素数集 $P,Q$ 满足 $|P|=11,\ |Q|=50$ 且
$$\left(\sum_{p\in P}1/p\right)\left(\sum_{q\in Q}1/q\right)=1.$$

没有预设任何素数的最大值。三个必要条件的推导和其中一类数值证书的可靠性已用 Lean 核验。覆盖所有输入的检查有外部 C++ 整数计算，整条排除结论尚未全部在 Lean 中重放。这里没有排除所有 61 项的可能性，更没有得到一般无解证明。

**与前人工作的衔接。** [Yicheng Qiao 公开的 61 项分组研究](https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12)已排除一边不超过 10 项及一边为 12 项，并对 11 项侧的多个前缀作了排除。[11 项计算说明](https://github.com/YichengQiao/erdos307-lean/blob/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12/computations/eleven19/METHOD-zh.md)中分离高素数、精确误差、模平方条件是本次的重要起点。双末项补全公式也见 [D. Phillips 的 C99](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/anatomy/NOTE-4.md)。[Vico Bonfioli 的稿件](https://github.com/ElVec1o/erdos307/blob/07ad490e900395fb74041c32edd9ac84f94a0692/paper/erdos307.tex)讨论了合并两侧后检验平方等式等方法。

本次不需要指定前四个素数。与上述一侧大小的排除合用，可得若总数为 61，两侧均至少 13 项。该合并推论使用了上游的外部检查。

## 一、先消去最大的素数

对有限素数集 $S$ 记 $D(S)=\prod_{p\in S}p,\ N(S)=\sum_{p\in S}D(S)/p,\ s(S)=N(S)/D(S)$。此处 $D$ 表示乘积，与合作者笔记的算术导数符号不同。$H_i$ 表示最小 $i$ 个素数的倒数和。

模 $p\in S$ 后，$N(S)$ 恰有一项非零，故分数既约。解必满足
$$D(Q)=N(P),\qquad D(P)=N(Q),\qquad P\cap Q=\varnothing.$$
由算术几何平均，$s(P)+s(Q)\ge 2$，最小的 61 个奇素数的倒数和不足 2，因此必须含 2。若 $P$ 全奇，则 $N(P)$ 是 11 个奇数的和，$D(Q)$ 也奇，矛盾。故 $2\in P$。

记 $z=\max P,\ G=P\setminus\{z\},\ x=\max G$。最小的 50 个奇素数的乘积大于 $2^{310}$，而 $N(P)\le11z^{10}$，因此 $z\ge10^9$。由 $s(P)+1/s(P)\le H_{60}+1/z$ 可得
$$0.92<s(G)<1.081.$$

若 $x<797$，把 $G$ 的开头写为 $2,u,v,w$。余下项按当前最小素数估计，由下界 $0.92$ 得 $u\le21$。若 $u=3$ 则 $v\le92$，且 $v\ge31$ 时 $w\le128$。若 $u\ge5$ 则 $v\le36$，由 $v\ge7$ 得 $w\le90$。因此
$$d=D(G)\le\max(2\cdot3\cdot29\cdot796^7,\ 2\cdot3\cdot92\cdot128\cdot796^6,\ 2\cdot21\cdot36\cdot90\cdot796^6)<2^{75}.$$
写 $a=N(G)$，有 $a<2^{76}$。由 $D(Q)=az+d,\ N(Q)=dz$ 精确得到
$$s(Q)=\frac1{s(G)}-\delta,\qquad
\delta=\frac{d}{s(G)D(Q)},\qquad 0<\delta<2^{-234}.\tag{1}$$
误差的符号和大小在后两段都很重要。

## 二、$x\ge797$ 的情形

记 $J=G\setminus\{x\}$，$F=J\cup Q$，$R=1/797+10^{-9}$。现在
$$s(F)\ge2-R,\qquad 0.94<s(J)<1.062.$$
后一式用 $s(P)+1/s(P)\le H_{59}+R$ 及 $0<s(P)-s(J)\le R$。$H_{58}+1/250000<2-R$，故 $F$ 所有项小于 250000。又 $H_{53}+H_{68}-H_{62}<2-R$，故在前 62 个素数之外至多有 5 项。

对 $p\in J$，$D(Q)p=N(Q)+p^2N(P\setminus\{p\})$，从而
$$s(Q)\equiv p\pmod{p^2}.\tag{2}$$
所有分母在这里都可逆。

[reverse.cpp](reverse.cpp) 先选前 62 个素数中略去的位置，再选外面的项。用 $L=2^{50}$ 和 $w_p=\lfloor L/p\rfloor$，放宽到 $\sum_{p\in F}w_p\ge2L-\lceil L/797\rceil-\lceil L/10^9\rceil-59$。递归只在剩下位置全部取最大可能质量还不够时停止，共 1,532,310 个并集。

$J$ 最小四项 $C$ 必在前 62 个内。固定 $C$ 后，用中国剩余定理将这四项的 (2) 合为模 $D(C)^2$ 的一个条件，右端记为 $v$。设 $E$ 为 $F$ 在前 62 项之外的部分，枚举 $E$ 中分给 $Q$ 的子集。若 $B$ 为 $J\setminus C$ 在前 62 项内的部分，则必须满足
$$s(B)\equiv s\big((F\setminus E)\setminus C\big)+s(E\cap Q)-v\pmod{D(C)^2}.$$
按 $|B|$ 建完整的表。相同键值保留全部候选，检查包含关系后直接检验其余五项的 (2)。本次有 315 个首四项选择，101,327,248 个通过前四个同余和包含检查的候选，所余为零。[原始输出](evidence/reverse.log)

## 三、$x<797$ 且 $\max Q\le300000$ 的情形

现在 $F=G\cup Q$ 有 60 项。只枚举并集，不枚举十项子集。由 (1) 知必有 $0<m<n<2^{76}$ 使
$$s(F)+\delta=n/m+m/n.$$
这里 $m,n$ 是 $d,a$ 中较小和较大的一个。$d=a$ 因互素且 $2\mid d$ 而不可能。另外 $n/m+m/n-2=(n-m)^2/(mn)>2^{-152}$，故 $s(F)>2$。

**一个并集用一个整数证书。** 记 $L=2^{246},\ R=2L,\ V=\sum_{p\in F}\lfloor L/p\rfloor,\ Y=\lfloor\sqrt{V^2-R^2}\rfloor,\ X=V+Y-R$。程序逐个要求 $V\ge R+2^{178}$。小于此值会报警，不能静默丢弃。取
$$s=L(n/m+m/n),\quad t=L(n/m-m/n).$$
则 $0\le s-V<2^{13}$，$s<3L$，$s^2-t^2=R^2$，$Y\ge2^{213}$。利用两平方差可得 $0\le(s+t)-(V+Y)<2^{51}$，于是
$$0\le E=(n-m)R-mX<2^{127}.\tag{3}$$

用带系数的欧几里得算法寻找
$$r=cR+eX,\quad \gcd(c,e)=1,\quad |e|\le2^{118},\quad 2^{129}\le r<2^{170}.\tag{4}$$
由 $mr+eE=R(mc+e(n-m))$，左端绝对值小于 $R$，故 $mc+e(n-m)=0$。因 $c,e$ 互素，$(m,n-m)$ 是 $(e,-c)$ 的非零整数倍，因而 $|E|\ge r$，与 (3) 矛盾。[Witness11.lean](Witness11.lean) 的 `no_approx` 证明了这个排除准则。

- [union.cpp](union.cpp) 按素数从小到大生成并集。用 $\lceil 2^{56}/p\rceil$ 向上舍入剪枝。每次行变换的系数矩阵形如 $\left(\begin{smallmatrix}A&-B\\-C&D\end{smallmatrix}\right)$ 且 $A,B,C,D\ge0,AD-BC=1$。高位只用来提出变换，接受前检查实际符号。当前两个余数均至少 $2^{129}$ 时，绝对系数与对面余数的乘积之和为 $R$，故每一系数中 $X$ 的系数绝对值至多 $2^{118}$。若快速步骤不合要求就从头用单步减法。共检查 **1,772,799,060** 个并集，例外为零。[日志](evidence/f300000.log)
- [verify60.cpp](verify60.cpp) 独立从前 59 项中选缺项，再补入外面的素数以及最后一项。规模检查使用 $2^{59}$ 向下舍入并预留 60 个单位。每个并集都以 GMP 大整数检查平方上下界、余数等式、系数范围和行列式。`certificate()` 所检验的行列式绝对值为 1，所以对应的一行有整数 Bézout 系数。[第二套完整运行](evidence/g300000.log)检查了同样的 1,772,799,060 个并集，其中 63,768 个切换至普通欧几里得算法，失败数为零。两条程序都不需要保存十几亿份证书。

## 四、$x<797$ 且 $t=\max Q>300000$ 的情形

写 $B=Q\setminus\{t\}$，$H=G\cup B$。由 (1)
$$s(H)+1/t+\delta=s(G)+1/s(G)\ge 2.$$
因此 $s(H)>2-1/300001-2^{-234}$。由前 58 项的和可得 $H$ 只含小于 797 的素数。$H$ 在最小 59 个素数之外至多有 5 项。

[integer.cpp](integer.cpp) 用 $L=2^{61}$，取 $v=\sum_{p\in G}\lfloor L/p\rfloor$，$u=\sum_{p\in H}\lfloor L/p\rfloor$，$M=\lceil L/300001\rceil$。所有可能的 $H$ 均在 $u\ge2L-M-64$ 的 50,481 个并集中。因 $v/L>0.9$ 且 $v/L\le s(G)<1.081$，函数 $s+1/s$ 在此区间的导数绝对值小于 1。于是
$$u-128\le v+L^2/v\le u+M+128.$$
用整数二分求出至多两个允许区间。在前 59 项之外的部分枚举分组。前 59 项中分给 $G$ 的至少有 5 项，最后五项按和排序查表，开头各项递归生成。表按最小可用下标向下取整分组，查表后用位掩码剔除不合法位置。

令 $g=2L-u+\lfloor(v-L)^2/v\rfloor$，则 $|g-L/t|<96$，已含 $H$ 的 59 个单位、$G$ 的 10 个单位、一次取整和 $L\delta$。当 $g>192$，令 $q=\lfloor L/g\rfloor$。按 $t\le q$ 或 $t\ge q+1$ 分类，必要条件是
$$\min(L-qg,(q+1)g-L)\le96(q+1).$$
小 $g$ 或可能通过时直接进入大整数检查。

设 $C=D(H),\ U=N(H)$。消去 $z$ 及对侧余下的乘积，得到唯一的
$$\boxed{t=\frac{d^4+adC}{(d^2+a^2)C-adU}}.$$
分母必须为正且整除分子。该公式等价于将 $t=(d^2+aD(B))/(dD(B)-aN(B))$ 的分子分母同乘 $d^2$。因此完全不需给 $t$ 设上限。

[整数版日志](evidence/iexact.log)记下 102,859,782,539 个区间内分组，其中 558,212,921 个进入精确检查，3 个分母非正，其余均不整除。[另一版](infinite.cpp)用不同的表和更宽的误差界，浮点只提出商的近似，每一步都用 128 位整数检查误差。这一版的[区间内分组总数](evidence/iall.log)相同，720,679,013 个进入终检，结果也为零。两版共享公式和主要分组逻辑。

## 五、验证边界与复算

- [Check11.lean](Check11.lean) 的 `E307.Level11.conditional` 直接以两组有限素数集为输入，并将三项外部工作全部列为假设。首段需要排除 `HighWitness`，中段需要为所有符合范围的并集提供 `Bracket` 和 `Row`，末段需要排除 `FarWitness`。Lean 没有读日志来代替这些假设。
- 在项目根目录运行 `./check-branches.sh` 编译和重放。运行 `python3 high11/audit.py` 复核小整数界、两种 59 项计数、植入的末项恒等式与模平方正例。运行 `./high11/replay.sh` 重算三段。另加 `SECOND=1` 可重跑第二套检查。需要支持 128 位整数的 C++17、64 位 GMP 和 GMPXX、Python 3。保留断言。
- `evidence/replay.log` 为 Lean 记录。各项计数的原始日志保留在 `evidence`。核心证明不依赖其他关于 61 项或预设高度的结论。

