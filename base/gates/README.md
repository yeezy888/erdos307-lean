# 算术导数何时同时给出两个平方值

2026 年 12 月 16 日　|　[原题](https://www.erdosproblems.com/307)　|　[Lean 总入口](Gates.lean)　|　[无警告编译和重放](evidence/verification.log)

**把两项平方条件一起使用，候选数的指数可以降到 $1/2$ 以下。** 这个计数覆盖所有无平方因子正整数，也允许每个整数自行选取两个偏移。Erdős 第 307 题还要求两组素数的倒数和互为倒数，下面的定理没有决定这样的解是否存在。

## 一　结论与一个确实命中的例子

对无平方因子的正整数 $n$，写

$$
\sigma(n)=\sum_{p\mid n}1/p,\qquad n'=n\sigma(n).
$$

其中 $p$ 只取素数，$1'=0$。这是通常的算术导数在无平方因子数上的取值。给定正整数 $X$，记 $L=\lfloor\log_2X\rfloor+2$。

**定理 1。** 记 $H(X)$ 为满足如下条件的无平方因子正整数 $n\le X$ 的个数。存在两个不同整数 $d<c\le L$，使得 $n'+cn$ 和 $n'+dn$ 都是非负平方数。则

$$
H(X)\le 2^{143} L^{13}X^{47/96}.
\tag{1}
$$

每个 $n$ 只计一次。允许 $c,d$ 随 $n$ 变化，无须事先固定，也无须另设下界。形式化陈述 `all_shifts` 是 (1) 的 96 次幂。特别地，`both_count` 给出了 $c=2,d=-2$ 这个子集的同一上界。这里 $X$ 限制的是合并后的 $n$。若按 $a,b$ 各自不超过 $M$ 的尺度理解，代入 $X=M^2$ 得到的幂次是 $47/48$。

举个非平凡的例子。$n=955155$ 无平方因子，$n'=535786$，有

$$
n'+2n=1564^2,\qquad n'+13n=3599^2.
$$

它满足定理中的一般条件。由于 $n'-2n<0$，它无法通过原题需要的两个特定平方条件。对 $X=10^6$ 的独立程序找到了 47 个至少有两项命中的 $n$，这个例子是其中最大的一个。

**原题在哪一步更强。** 若 $a,b$ 是原题两组素数的乘积，$a'$ 与 $a$ 互素，$b'$ 与 $b$ 互素。所以 $\sigma(a)\sigma(b)=1$ 迫使 $a'=b,b'=a$。这两式使 $n=ab$ 无平方因子，且 $n'=a^2+b^2$，从而

$$
n'\pm 2n=(a\pm b)^2.
\tag{2}
$$

反过来，两个特定的平方根 $y,z$ 只保证可取 $a=(y+z)/2,\ b=(y-z)/2$，满足 $ab=n$ 与 $n'=a^2+b^2$。从 $a'b+ab'=a^2+b^2$ 模 $a,b$ 分别化简可得

$$
a'=b+i a,\qquad b'=a-i b
$$

对某个整数 $i$ 成立。**最后还需要 $i=0$。** 这个差别在已有的算术导数研究中称为偏移。下面的证明对所有可能的偏移一起给出上界，并不把它们强制成零。

## 二　把两个平方根分到互素的两侧

我们实际证明了稍强的定理。令 $L\ge2$ 为整数，允许任意 $X\le 2^L$。计数满足

$$
0\le z<y,\qquad y^2\le 2Ln,\qquad y^2\equiv z^2\equiv n'\pmod n
\tag{3}
$$

的无平方因子整数 $1\le n\le X$，其中 $y,z$ 为整数。**定理 2** 断言这个计数也至多为 $2^{143}L^{13}X^{47/96}$。由 $n'\le Ln$ 即可推出定理 1。这里两个根只要求作为整数不同，允许它们模 $n$ 相同。[定义](Roots.lean)　[一般不等式](RootCount.lean)

### 消去偶数的例外

若 $n$ 奇，取 $U=y+z,\ V=y-z,\ g=4$。若 $n$ 偶，则 $n'$ 与 $n$ 互素，所以 $y,z$ 都是奇数。此时取 $U=(y+z)/2,\ V=(y-z)/2,\ g=1$。$U+V=y$ 为奇数，故 $UV$ 为偶数。由 $n\mid4UV$ 和 $4\mid (UV)^2$ 得 $n\mid (UV)^3$。因为 $n$ 无平方因子，$n\mid UV$。两种情形都给出

$$
g\in\{1,4\},\quad (g,n)=1,\quad U,V>0,\quad n\mid UV,\quad
(U+V)^2=g y^2\le 8Ln.
$$

取 $ab=n$，$a\mid U,\ b\mid V$，例如取 $a=\gcd(n,U)$。写 $U=ar,\ V=bs$。因 $n$ 无平方因子，$a,b$ 互素，且

$$
1\le rs\le 2L,\qquad \max(a,b)^2\le8Ln.
\tag{4}
$$

第一项用的是 $4UV\le(U+V)^2$。模 $ab$ 有 $(ar+bs)^2\equiv g(a'b+ab')$。模 $a$ 约去 $b$，模 $b$ 约去 $a$，存在整数 $i,j$ 满足

$$
g a'=s^2 b+i a,\qquad g b'=r^2 a+j b.
\tag{5}
$$

由 $s^2 b^2\le8Lab$ 与 $g a'\le4La$ 可知 $|i|\le 8L$，同理 $|j|\le8L$。形式化证明见 [RootLines.lean](RootLines.lean) 和 [RootCover.lean](RootCover.lean)。

## 三　为什么带偏移的两式仍能用同一套计数

将 (5) 推广为 $g a'=u b+i a,\ g b'=v a+j b$。暂时固定正整数 $g,u,v$ 和任意整数 $i,j$。只考虑互素的无平方因子整数 $a,b$，且 $(g,ab)=1$。写

$$
\alpha=g\sigma(a)-i=u b/a,\qquad \beta=g\sigma(b)-j=v a/b.
$$

于是 $\alpha,\beta>0$ 且 $\alpha\beta=uv$ 是正整数。取整数 $T>1,\ J\ge1$，满足 $16T^{48}\le2^J$，假设 $a,b\le T^{48}$，它们各自的不同素因子数至多 $J$，且 $2g\alpha,2g\beta\le J$。我们的中间定理是

$$
\#\{(a,b)\text{ 满足上述条件}\}\le 2^{33} J^8 T^{47}.
\tag{6}
$$

附加偏移后需要重做两个环节。下面给出全部关键估计，具体量词和常数可直接对照 `affine_count`。

### 与另一侧因子的同余

若 $h\mid b$，写 $b=ht$。由 $b'=h't+ht'$，消去 $t$ 得

$$
h'(g^2 a'-g i a)=uvha+h^2(ujt-ug t').
$$

由于 $a,g,h'$ 均与 $h$ 互素，故

$$
\sigma(a)\equiv g^{-2}(gi+uv\,h/h')\pmod {h^2}.
\tag{7}
$$

逆元均在模 $h^2$ 下取。$h=1$ 时同余条件为空。即使 $uv$ 与 $h$ 有公因子也无妨。右端只依赖于 $h$ 和已固定的五个参数。固定 $a$ 后，第一条等式还唯一确定 $b$。见 [Affine.lean](Affine.lean)。

### 实数一侧的严格间隔

从 $a,b$ 分别保留因子 $a_0,b_0$，令 $m=a_0 b_0$，省去的部分对两个量的贡献为 $R=g\sigma(a/a_0)$ 和 $S=g\sigma(b/b_0)$。若至少省去一个素数，不妨设 $S>0$。假如所有省去的素数均大于 $J^2 m$，则

$$
2m R\beta<1,\qquad 2m S\alpha<1.
$$

这是因为每侧至多 $J$ 项，且 $2g\alpha,2g\beta\le J$。由 $\alpha\beta\ge1$ 得 $R<\alpha$。因此

$$
0<m\big(\alpha\beta-(\alpha-R)(\beta-S)\big)<1.
$$

严格正性来自 $R\beta+(\alpha-R)S>0$。另一方面，$a_0(\alpha-R)$ 和 $b_0(\beta-S)$ 都是整数，故中间的量是整数，矛盾。这个推理先保证符号，再利用整数性，适用于正负任意偏移。见 [AffineGap.lean](AffineGap.lean)。

### 分两类处理素因子

若任一侧的乘积小于 $T^{19}$，由唯一性共至多 $2T^{19}$ 对。以下假设两侧都不小于 $T^{19}$。

若有素数 $p\mid a$ 和因子 $h\mid b$ 满足 $T\le h\le p/T$，固定 $a/p,h$ 后，(7) 确定 $1/p$ 从而也确定 $p$ 模 $h^2$ 的值。在 $P\le p<2P,\ W\le h<2W$ 中，个数至多

$$
(T^{48}/P)\,W(2P/W^2+1)\le6T^{47}.
$$

用到了 $2W\ge T,\ WT\le2P$。以二的幂分段，两种方向总计至多 $12(J+1)^2T^{47}$ 对。见 [AffineLarge.lean](AffineLarge.lean)。

否则，两侧每个素因子均不超过 $J^2 T^4$。证明如下。若 $p\mid a$ 超过此界，则 $b$ 中小于 $T$ 的素因子之积必小于 $T$，否则逐个相乘到第一次达到 $T$ 就产生了适合上段的因子。故存在 $q\mid b,\ q\ge T$，且 $q>p/T>J^2T^3$。用 $q$ 反过来推得 $a$ 中小于 $T$ 的素因子之积也小于 $T$。两边各自只保留小于 $T$ 的因子，得 $m<T^2$。省去的每个素数都大于 $J^2 T^2$，这与刚才的严格间隔矛盾。

### 行列式的平方筛

对余下的情形，将 $a$ 写成 $xy$，两因子均至多 $J^2 T^{26}$。若 $a<T^{22}$ 取一边为 1，否则在素因子积首次达到 $T^{22}$ 处切分。类似地在 $b$ 中找到 $T^{19}\le h\le J^2 T^{23}$。取二的幂 $R,S,W$ 满足

$$
\begin{gathered}
x\le R^2\le16x,\quad y\le S^2\le16y,\quad W\le h<2W,\\
3\le R,S\le4JT^{13},\quad RS\le16T^{24},\quad
T^{19}\le 2W,\quad W\le J^2T^{23}.
\end{gathered}
$$

给定 $h$，(7) 要求 $\sigma(x)+\sigma(y)$ 落在一个确定的同余类。令 $E_h(Y)$ 为满足 $h^2\mid\Delta(l,t)=l't-lt'$ 的无平方因子有序对 $l,t\le Y$ 的数量，并记 $\mathcal E(Y,W)=\sum_{W\le h<2W}E_h(Y)$。先对同余类、再对 $h$ 用柯西不等式，可得每组参数内的解数 $Z$ 满足

$$
Z^2\le\mathcal E(R^2,W)\mathcal E(S^2,W).
$$

这里允许在估计 $E_h$ 时放弃分母互素的限制，只会扩大集合。需要的关键估计是

$$
\mathcal E(R^2,W)W^2\le R^2(W^3+3208J^5 R^5).
\tag{8}
$$

为说明 (8)，置 $Y=R^2\le2^J$。对角线贡献至多 $WY$。对 $l\ne t$，既约分母唯一性给出 $\Delta\ne0$，且 $|\Delta|\le JY^2$。若 $\Delta=m h^2$，那么 $0<|m|\le JY^2/W^2$。给定 $l,t,m$ 后正的 $h$ 唯一。固定 $m$，用所有不超过 $R$ 的奇素数 $p$ 做平方筛，记它们的个数为 $B$。切比雪夫估计给出 $R\le4JB$。令 $\chi_p$ 是二次特征，检验量为

$$
\chi_p(m)\chi_p(l)\chi_p(t)\chi_p(\sigma_p(l)-\sigma_p(t)).
$$

这里 $\sigma_p$ 为模 $p$ 的分数，分母为零时置零。对命中项，检验量在 $p\nmid lt\Delta$ 时等于 1，其余取零。坏素数数目至多 $5J$，因为 $0<|lt\Delta|\le Y^5$。

对于两辅助素数 $p,q$，将整数按 $(\sigma_p,\sigma_q)$ 分组，累加绝对值不超过 1 的权重。每个向量的平方范数由相同标签的有序对数控制。由恒等式 $\sum_z\chi_p(z-i)\chi_p(z-j)=p\,\mathbf 1_{i=j}-1$，二坐标差核的算子范数至多 $\sqrt{pq}\le R$。即使 $p=q$ 也成立。相同标签的有序对数对 $p,q$ 求和，至多为 $YB^2+Y^2(5J)^2$，因为不同的 $l,t$ 碰撞时 $p,q$ 都整除 $lt\Delta$。若 $B\ge10J$，将检验量的素数和平方后展开再用这个界，得到固定 $m$ 的命中数至多

$$
4R(YB^2+Y^2(5J)^2)/B^2\le1604 J^4 RY.
$$

若 $B<10J$，同一个界也由平凡估计 $Y^2$ 得出。对正负 $m$ 求和便是 (8)。见 [Sieve.lean](Sieve.lean)、[SquareBound.lean](SquareBound.lean)、[Energy.lean](Energy.lean)。

现在写 $C=3208J^5$，有 $Z^2W^4\le(RS)^2(W^3+CR^5)(W^3+CS^5)$。展开后除以 $W^4$，四项的 $T$ 次数依次不超过 $48+46,\ 48+65-19,\ 48+65-19,\ 168-76$，逐项上界为 $2^{56}J^{10}T^{94}$。因此 $Z\le2^{29}J^5T^{47}$。见 [AffineBox.lean](AffineBox.lean)。

## 四　总计数与取整

上述分段至多有 $(J+1)^3$ 组，故

$$
2T^{19}+12(J+1)^2T^{47}+(J+1)^3 2^{29}J^5T^{47}
\le 2^{33}J^8T^{47}.
$$

这就证明了 (6)。回到 (5)，令 $J=64L$，再令

$$
T=2^{\lfloor(\lfloor\log_2(8LX)\rfloor)/96\rfloor+1}.
$$

则 $8LX\le T^{96}\le2^{99}LX$，且 $16T^{48}\le2^{64L}$。由 (4) 可知 $a,b\le T^{48}$。又有 $2g\alpha=2gs^2 b/a\le64L$，另一个界对称。两个数各自的素因子数均不超过 $L$。放宽 $1\le g\le4$，再按 $1\le r,s\le2L$ 和 $|i|,|j|\le8L$ 划分，共至多

$$
4(2L)^2(16L+1)^2\le2^{13}L^4
$$

组。因每个有序对只给出一个乘积，允许一个 $n$ 有多种表示。总数至多 $2^{94}L^{12}T^{47}$。用 $T^{96}\le2^{99}LX$，注意 $94+99\cdot47/96<143$ 且 $12+47/96<13$，得到 (1) 和定理 2。

**推论。** 对无平方因子数 $n$，考虑与 $n'$ 模 $n$ 同余的平方。至多 $O(X^{95/192})$ 个 $n\le X$ 能有两个不同的非负整数根都不超过 $n^{1/2+1/4992}$。取 $L=\lceil X^{1/2496}\rceil+\lfloor\log_2 X\rfloor+2$，代入定理 2 即得。此推论是手算的渐近解读。

## 五　核验与出处

- [Gates.lean](Gates.lean) 定义一般偏移和两个特定符号，并由 `cycle_both` 直接从原题推出 (2)。[RootCount.lean](RootCount.lean) 的 `repeat_bound` 证明定理 2。[AffineCount.lean](AffineCount.lean) 的 `affine_count` 证明 (6)。定理使用无平方因子的自然数和有限素数集合两种表示。[Roots.lean](Roots.lean) 证明了两种表示间所用的分解与乘法公式。
- Lean 4.31.0 和 Mathlib v4.31.0。30 个模块从源码重新编译，普通及 `--fresh` 重放通过。[五个中间步骤及一个最终符号的改错实验](evidence/controls.log) 均未通过原证明。顶层声明只用 `propext`、`Classical.choice` 和 `Quot.sound`。解压后可执行 `lake update`、`lake exe cache get`、`USE_LAKE=1 bash check.sh`、`USE_LAKE=1 bash controls.sh` 和 `python3 -B independent.py`。首次获取依赖需要网络。本次核验复用已安装的 Mathlib。
- [独立复算](evidence/independent.log) 使用另写的素数筛和整数运算。$X=10^6,\ L=21$ 时，无平方因子数共 607,926 个，至少两个不同偏移命中的有 47 个，满足较宽的 (3) 的有 111 个，两个特定符号同时命中的有 0 个。另抽查 3,447 组仿射方程及 14,356 个整数间隔。这些程序仅用于排错。
- [Vico Bonfioli 的手稿](https://github.com/ElVec1o/erdos307/blob/07ad490e900395fb74041c32edd9ac84f94a0692/paper/erdos307.tex#L5314-L5325) 研究了双平方判据与偏移。[D. Phillips 的 C100](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/anatomy/NOTE-4.md) 讨论了相同的还原及额外限制。[Phillips 的因子区间与局部同余](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/two-cycles/WINDOW.md) 与 [Heath-Brown 的平方筛](https://doi.org/10.1007/BF01475576) 是这里使用的方法背景。本文把来自两个短平方根的仿射方程送入同一个计数证明。
- 以上结论不包含首创性判断。此稿、推导和形式化由 AI 在本地研究中完成，未经外部同行评议。Lean 校验的是所列形式化声明，未对文献定位或文字解释做机器证明。
