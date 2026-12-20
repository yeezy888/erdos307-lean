# Erdős 第 307 题续研 · 从固定差到任意和差的计数

2026 年 12 月 16 日　|　本地研究笔记　|　[原题](https://www.erdosproblems.com/307)　|　[Lean 总入口](Results.lean)

**结论仍是部分进展。** 没有找到原题的素数解，也没有证明无解。本轮最有用的是两个不预设素数个数的计数定理，以及对三素数构造的一组限制。所有带有 Lean 入口的有限不等式都已在本机用 Lean 4.31.0 核验。下文的大 $O$ 记号是对这些显式不等式的数学解读。

## 先看三个结果

| 问题 | 得到的结论 | Lean |
|---|---|---|
| 若 $a,b$ 是两边素数乘积，固定 $b-a$ 或 $a+b$，能有多少组解？ | $a,b\le M$ 时，每个给定值的有序解数至多 $O(\sqrt M\,\log^2(2M))$，常数与所给的值无关。也可以只看 $a$ 落在一个短区间的情形 | [uniform_slices](Slices.lean) |
| 算术导数满足 $n'=n+c$ 的非平凡整数有多少？ | 对任意非零整数 $c$，$n\le X$ 时有 $O(\sqrt{X\log(2X)}+\lvert c\rvert)$ 个。**允许重复素因子**，只排除某个 $p^p\mid n$ 的情形 | [sqrt_bound](Cycles.lean) |
| Qiao 的两块构造能否继续缩小范围？ | 两块的素因子数模 8 完全确定。第二种情形迫使 $q>7^7m^6+2m+2$，其中 $q\equiv1\pmod4$ 时还要更大 | [alternatives](Results.lean) |

**阅读顺序。** 关心原题先读第一节。希望复核和已有工作的定量差异，直接读第二节。第三节是可以单独使用的代数引理。最后一节列出还缺的步骤。

## 一　同一个和或差能容纳多少解

对于有限素数集 $S$，记

$$
D(S)=\prod_{p\in S}p,\qquad \sigma(S)=\sum_{p\in S}\frac1p,\qquad
N(S)=D(S)\sigma(S).
$$

对原题的一个解 $(P,Q)$ 令 $a=D(P), b=D(Q)$。模 $p\in S$ 时，$N(S)$ 中只有 $D(S)/p$ 非零，故 $(D(S),N(S))=1$。两边既约分数互为倒数，得到

$$
N(P)=b,\qquad N(Q)=a,\qquad P\cap Q=\varnothing.
$$

这是已知的基本等价关系。对无平方因子的正整数，算术导数就是 $N$，所以还可以写成 $a'=b,b'=a$。以下把解按有序对计数，交换两边一般视为另一个解。

### 定理 1　每个和与差的统一上界

令 $\mathcal F$ 是任意一族解，满足 $L\le a\le L+X$，且 $|P|\,|Q|\le H$，其中 $H\ge1$。要求全族有相同的差 $b-a$，或全族有相同的和 $a+b$。两个条件任选一个。置

$$
t=\lfloor\sqrt{2HX}\rfloor,\qquad V=t+2H.
$$

那么

$$
|\mathcal F|\ \le\ (1+\lfloor\log_2 V\rfloor)(V+t). \tag{1}
$$

取 $a,b\le M$ 时，可以用 $H=(1+\lfloor\log_2 M\rfloor)^2$，因为 $2^{|P|}\le a$，另一边同理。令 $L=0,X=M$ 即得表中的统一估计。若只知道 $a$ 所在的区间和两边项数乘积，可以直接用 (1)，无须额外为 $b$ 设高度上限。

### 证明的第一步　足够稠密的因子

设 $T\subsetneq P\cup Q$，$A=T\cap P, B=T\cap Q$。从完整的矩形 $P\times Q$ 中至少删去了一项正数，故

$$
1-\sigma(A)\sigma(B)
=\frac{D(T)-N(A)N(B)}{D(T)}\ \ge\ \frac1{D(T)}.
$$

假如每个遗漏素数都大于 $H D(T)$，则每项删掉的 $1/(pq)$ 都小于 $1/(H D(T))$，而删掉的项数至多 $H$，矛盾。因此总有一个遗漏素数不超过 $H D(T)$。[Lean 中的矩形差估计](UnionCover.lean)

这说明从空集开始，总能逐次加入满足 $p\le H D(T)$ 的素数。每次已有的子集乘积和它们的 $p$ 倍都会保留下来。因此对每个整数 $2\le v\le ab$，都存在一个子集，其乘积在 $[v,Hv]$ 中。具体地，旧乘积为 $E$，若 $v\le E$ 用旧解；若 $E<v\le p$ 取 $p$；若 $v>\max(E,p)$，先按目标 $v/p$ 取旧因子再乘 $p$。对于非整数目标，可从开始就把目标写成 $s d\ge v$，每次把整数乘子 $s$ 换成 $sp$，避免上取整损失。这个细节对应 [Flex.extend](Window.lean)。

### 证明的第二步　共享因子强制平方间距

令两组解的乘积分别为 $(a,b)$ 和 $(\tilde a,\tilde b)$。若 $p$ 同时出现在两组的第一边，则

$$
b\equiv a/p\pmod p,\qquad \tilde b\equiv\tilde a/p\pmod p.
$$

由于 $a,\tilde a$ 都被 $p$ 整除，固定和或差使得 $b\equiv\tilde b\pmod p$。于是 $p^2\mid a-\tilde a$。若 $p$ 同时出现在两组的第二边，交换角色得到 $p^2\mid b-\tilde b$，再用固定和或差转回第一边。

因而，若两组都在第一边含有乘积为 $r$ 的素数子集，在第二边含有乘积为 $s$ 的素数子集，则

$$
(rs)^2\mid a-\tilde a. \tag{2}
$$

这里用到素因子分解唯一与 $(r,s)=1$。同一个 $a$ 决定 $P$，又由 $N(P)$ 决定 $Q$，故不同有序解的 $a$ 不同。[平方间距证明](PairTags.lean)

### 证明的第三步　把所有可能的因子相加

取正整数 $u$，写 $V_0=H(u+1)$。若 $ab>u$，由第一步选出 $u<rs\le V_0$。若 $ab\le u$，直接用 $(r,s)=(a,b)$，这时给定 $(r,s)$ 最多对应一个解。否则由 (2)，每个 $(r,s)$ 至多有 $1+\lfloor X/(rs)^2\rfloor$ 个解。重复计数只增大上界。因此

$$
|\mathcal F|
\le \sum_{r\le V_0}\left(\left\lfloor\frac{V_0}r\right\rfloor
+\sum_{s>u/r}\left\lfloor\frac{X}{r^2s^2}\right\rfloor\right)
\le (1+\lfloor\log_2 V_0\rfloor)
\left(V_0+\left\lfloor\frac{2X}u\right\rfloor\right).
$$

第二个不等式可由 $1/s^2\le2/s-2/(s+1)$ 和按 $2^j\le r<2^{j+1}$ 分组求和得到。Lean 直接证明带整数除法的版本，见 [Hyperbola](Hyperbola.lean)。最后取 $u=\lfloor t/H\rfloor+1$，则 $V_0\le V$ 且 $2X/u<t+1$，得到 (1)。[完整计数证明](Slices.lean)

### 为什么这没有解出原题

(2) 利用的是两个不同解之间的关系。它控制解与解的距离，无法阻止一个孤立的解。更重要的是，把所有可能的差逐个相加会损失一个 $M$ 量级的因子。因此不能把 (1) 当成不固定和差时的上界，也不能推出解总数有限。

## 二　算术导数的平移方程

对 $n=\prod_{p\in S}p^{e_p}>0$，定义 $n'=\sum_{p\in S}e_p n/p$。称 $n$ 非平凡，是指对每个 $p\in S$ 都有 $e_p<p$。这是针对平移方程的用语。原题的两边乘积均无平方因子，自动满足这个条件。

### 定理 2　短区间计数

固定 $c\in\mathbb Z\setminus\{0\}$，取非负整数 $L,X$，设 $L+X\ge1$。置
$$
J=1+\lfloor\log_2(L+X)\rfloor,\qquad t=\lfloor\sqrt{2JX}\rfloor.
$$
区间 $[L,L+X]$ 中满足 $n'=n+c$ 的非平凡正整数个数至多

$$
\boxed{\max\{t+4J,\,2|c|\}+t.} \tag{3}
$$

当 $L=0$ 且 $0<|c|\le X^{1/20}$ 时，(3) 一致给出 $O(\sqrt{X\log(2X)})$。[Phillips 的 C66 定理 D](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/two-cycles/SHIFTED_LINES.md) 在相同的参数范围写下的是 $X^{3/5}\exp(O(\log X/\log\log X))$。这里比较的是该版本的这条命题，未主张文献中的首次结果。对于 $c=\pm1$ 的特殊情况，已有更细的专门估计。

### 证明

**固定素因子的指数。** 设 $D=\prod_{p\in S}p$，$K=n/D$，$W(S)=\sum_{p\in S}e_p D/p$。则

$$
n=KD,\qquad n'=KW(S),\qquad c=K(W(S)-D).
$$

因为 $0<e_p<p$，有 $\gcd(W(S),D)=1$，所以 $e_p=1+v_p(|c|)$。在同一条方程上，如果知道素数集合，就知道整个整数。此结构是已知结果，见 [Grau、Oller-Marcén 与 Sadornil](https://arxiv.org/abs/2111.14211) 及 Phillips 文中引用的前人工作。[本地 Lean 推导](Weighted.lean)

**同一因子的平方间距。** 对任何 $T\subseteq S$ 写 $d=D(T)$，在 $W(T)$ 中使用同样的权 $e_p=1+v_p(|c|)$。则
$$
c\equiv (n/d) W(T) \pmod d,\qquad \gcd(W(T),d)=1.
$$
由此，$d$ 决定 $n\bmod d^2$，即使 $d$ 与 $K$ 有共同因子也成立。这里没有在模 $d$ 下约去 $K$。[Lean 中的 spacing](Packing.lean)

**只控制一个区间就够了。** 这是在已有稠密因子方法上作的调整。按 $p\le 2J D(A)$ 逐个把素数加入 $A$，直到再也加不了为止。记 $B=S\setminus A$，$E=D(A),F=D(B)$。第一节的因子选取引理适用于 $A$，倍数为 $2J$。另一方面，每个 $p\in B$ 都有 $p>2JE$，且 $\sum e_p\le J$，故 $2E W(B)\le F$。再用
$$
\frac cK=(W(A)-E)F+E W(B).
$$
$W(A)-E$ 是非零整数，因为两项互素且 $A=\varnothing$ 时分别为 $0,1$。从而 $F/2\le |c|/K$。即使最后剩下一批很大的素数，它们的乘积也不超过 $2|c|$。

若 $D\ge u+1$，则存在
$$
d\mid D,\qquad u+1\le d\le \max\{2J(u+1),\,2|c|\}.
$$
当 $F\ge u+1$ 时取 $F$ 即可，否则从 $A$ 选因子补足 $F$。只要求覆盖目标区间，省去了对所有相邻因子间隔的统一要求。[Lean 中的 window](Window.lean)

**计数。** 若 $D\le u$ 则直接以 $D$ 标记，每个标记对应至多一个整数。对较大的标记 $d$，用平方间距得到至多 $1+\lfloor X/d^2\rfloor$ 个整数。求和并用 $1/d^2\le1/(d-1)-1/d$ 得到
$$
\#\{n\}\ \le\ \max\{2J(u+1),2|c|\}+\lfloor X/u\rfloor.
$$
取 $u=\lfloor t/(2J)\rfloor+1$，即得 (3)。[整数除法求和](LineBound.lean) 与 [参数优化](Cycles.lean) 都由 Lean 核验。

对于原题，$c=b-a\ne0$，第一边满足 $a'=a+c$，第二边满足 $b'=b-c$。因此，差值较小时可用 (3)，差值大时用 (1)。这两个上界都没有声称单条平移方程的解必然给出原题的解。



## 三　两块构造给出的无限族限制

[Yicheng Qiao 的 2026 年 12 月构造](https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12) 取奇素数 $q$、正奇数 $m$，令 $h=q+2$，$y=hm^2-2$ 也是素数且不同于 $q$。第一边为 $\{2,q,y\}$。若存在配对，第二边 $Q$ 的乘积为
$$
hy+2q=(hm-2)(hm+2)=UV.
$$
$U,V$ 都是奇数，差为 4，因此互素。写 $A,B$ 分别为它们的素因子集。Qiao 已给出下述两种情形的等价刻画，本地 [Blocks](Blocks.lean) 从原题的分数等式重新推出所需方向。

$$
N(A)+q=qm+eU,\qquad N(B)+eV=q(m+1),\qquad e\in\{0,1\}.
$$

这是因为 $VN(A)+UN(B)=2qy=Vq(m-1)+Uq(m+1)$。模 $U$ 约去 $V$，再用 $0\le q(m-1)<U$ 和 $q(m+1)<2V$ 即可。

### 定理 3　每一块的素因子数

令 $\epsilon=1$ 当 $q\equiv1\pmod4$，$\epsilon=-1$ 当 $q\equiv3\pmod4$。一般公式是

$$
\lvert A\rvert\equiv\epsilon-1+e,\qquad \lvert B\rvert\equiv\epsilon+1-e\pmod8.
$$

| 情形 | $q\bmod 4$ | $\lvert A\rvert\bmod8$ | $\lvert B\rvert\bmod8$ | 必要条件 |
|---|---:|---:|---:|---|
| $e=0$ | 1 | 0 | 2 | 两块均为偶数项 |
| $e=0$ | 3 | 6 | 0 | $q=3$ 时只能落在这一行 |
| $e=1$ | 1 | 1 | 1 | $\lvert B\rvert\ge9,\ q>9^9m^8+2m+2$ |
| $e=1$ | 3 | 7 | 7 | $\lvert B\rvert\ge7,\ q>7^7m^6+2m+2$ |

**证明计数公式。** 对任意无平方因子的奇数 $n$，记其素因子个数为 $\omega(n)$，$n'$ 为算术导数，$\chi_n(t)=(t/n)$ 是雅可比符号。以下在模 8 下计算，记 $F_n(t)=2(1-\chi_n(t))$。当相关数互素时，$F_n(uv)=F_n(u)+F_n(v)$，且二次互反律给出
$$
F_v(u)+F_u(v)=(u-1)(v-1)
$$
（$u,v$ 都为奇数）。因而
$$
\omega(n)\equiv 1+n(n'-1)+F_n(n')\pmod8. \tag{4}
$$

例如利用归纳，从 $n$ 加入奇素数 $p\nmid n$，新导数为 $n+pn'$。新符号项为 $F_n(n')+(p-1)(n-1)$。利用 $p^2\equiv n^2\equiv1\pmod8$ 展开，(4) 右边恰增 1。起点 $n=1$ 取空积，雅可比符号分母为 1 时取值 1。参见 [Count8](Count8.lean)。这个基础规律也可以从 [Phillips 的 C38、C39](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/CLAIMS.md) 合并得到。这里采用了便于代入分块方程的写法。

代入 $hN(A)\equiv-q^2\pmod U$ 与 $hN(B)\equiv q^2\pmod V$，再以 $U\equiv-2,V\equiv2\pmod h$ 应用互反律，得到
$$
\begin{aligned}
F_U(N(A))&=2(U-1)+(h-1)(U-1)+2(h-1)+F_h(2),\\
F_V(N(B))&=(h-1)(V-1)+F_h(2).
\end{aligned}
$$
代入 (4)，两块分别化为 $1+3q+F_h(2)+e$ 和 $3+3q+F_h(2)-e$。用 2 的补充律检查 $q\bmod8$ 的四个奇数剩余类，有 $1+3q+F_h(2)=\epsilon-1$。细节在 [Signs](Signs.lean) 和 [Block8](Block8.lean)。

**证明增长界。** 只看 $e=1$，写 $k=|B|$，$D(B)=V$，$N(B)=w$。此时
$$
q=w+2m+2,\qquad V=m w+2(m+1)^2.
$$
若 $k=1$，则 $w=1$，从而 $V=(2m+1)(m+2)$，不可能为素数。结合计数公式得表中的 $k$ 下界。对 $k$ 个正整数 $V/p$ 用算术平均与几何平均不等式，
$$
w^k\ge k^k V^{k-1} > k^k (m w)^{k-1}.
$$
约去 $w^{k-1}$ 即得 $q>k^k m^{k-1}+2m+2$。[Growth](Growth.lean) 里的均值不等式只用整数，证明采用逐对平衡。

**边界。** 这是 Qiao 特定构造的必要条件。它排除了第二种情形的大片参数区间，但没有排除第一种情形。尤其不能借此宣布所有 $\{2,3,y\}$ 都无解，因为这里还假设了 $y+2=5m^2$。

## 四　复核与来源

这些证明在第 307 题的既有研究上继续。基本互素和算术导数等价关系可参见 [Bonfioli 固定版本](https://github.com/ElVec1o/erdos307/blob/07ad490e900395fb74041c32edd9ac84f94a0692/paper/erdos307.tex)。稠密因子和短区间方法的来源是 [Yi Yu 的第 313 题笔记](https://doi.org/10.5281/zenodo.24720979) 和 [Phillips 对该方法的整理和推广](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/twist-ladder/RARITY.md)。本文对 Yu 方法的了解主要来自后者。Phillips 的文献也已讨论过两组解的行列式整除性和矩阵方法，参见 [C81 等条目](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/CLAIMS.md)。本地侧重把平方间距与乘积因子区间相结合，并逐条核验。未完成全部优先权检索，本笔记未经同行评审。

这里的「已核验」只针对 Lean 陈述，不意味着机器核验了文献判断或研究价值。可从 [Results.lean](Results.lean) 进入。所有 Lean 模块直接依赖 Mathlib 或同目录源码。它们没有导入数值搜索结果，新目录也不依赖上一轮的大型证书。

- 本机运行 `./check.sh` 会从源代码编译 16 个模块，检查公理，再用 `leanchecker -v --fresh Results` 重放。工作目录为 `general`，使用上一级 `env.sh` 所指向的现有 Mathlib 安装。[查看核验日志](evidence/verification.log)
- 独立解压后安装 Lean 4.31.0，进入解压目录，执行 `lake update`、`lake exe cache get`、`USE_LAKE=1 ./check.sh`。此次实测采用上一条路径。
- 主定理依赖的公理仅有 `propext`、`Classical.choice`、`Quot.sound`。数学陈述和反例测试需要分别判断。没有公开发布或代作者投稿。


### 与 Lean 独立的失误检查

运行 `python3 -B regression.py` 会从乘积法则递推普通整数的算术导数，独立于 Lean 的素因子求和定义。到 $10^6$ 为止，有 721,990 个正整数符合非平凡条件，其中 114,064 个有重复素因子。程序测试了 553,964 对差值相同的整数、784,301 个相邻因子间隔、50,000 个固定种子的随机短区间和 405,286 个无平方因子的奇数（包括 1）。还检查了 25,960 次分块公式代入，这些代入没有要求真有一对素数解。[复算日志](evidence/regression.log)

先运行 `./check.sh`，再运行 `./controls.sh`。后者在隔离副本中把平方模数换成立方，把指数公式中的 $+1$ 改成 $+2$，改动分块的一格余数，并删去一项上界。这四次测试都无法沿用原证明通过编译。[负向测试日志](evidence/controls.log) 这说明现有证明能发现这些改动，并不说明任意加强命题都是假的。

### 尚未解决的研究问题

1. 能否取一个随解变化的量，保留同余推理，同时使它的可能值远少于 $M^{1/2}$ 个？这是将第一节推进到不固定和差的关键。
2. 能否强迫某一块合数分母出现？[Phillips 的 973 项两两互素整数例子](https://github.com/duggiephresh/unit-fraction-solutions/tree/29ba6dd3a62d41e2be8b26329a8117e5c8bee79d/erdos307-coprime) 说明只靠两两互素、正性和分母大于 1 的条件不可能否定原题。
3. 两块计数约束能否结合素性排除第一种情形？例如 $q=3$ 时，必须同时有 $5N(A)=3U-9$ 和 $5N(B)=3V+9$，并满足 $V-U=4$。这仍是很强的同步约束。

