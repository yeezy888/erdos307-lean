# Erdős 第 307 题的一条幂次节省估计

2026 年 12 月 16 日　|　本地研究草稿　|　[问题原页](https://www.erdosproblems.com/307)　|　[合并修订稿](../../paper/Ye_Tao_Erdos307_ZH.pdf)

**这是一份计数定理的证明草稿，原题仍未解决。** 这里不要求任何两个解有相同的和或差。下面的全体解显式上界已通过 Lean 4.31.0 编译和空环境重放。[主定理源码](Power.lean)　[核验日志](evidence/verification.log)。文末区分形式化定理、推论与文献判断。

## 一　结论和关键想法

对无平方因子的正整数 $n$ 写

$$
s(n)=\sum_{p\mid n}\frac1p,\quad n^*=n\,s(n).
$$

这里及以下 $p$ 表示素数，$s(1)=1^*=0$。令 $C(X)$ 为满足 $s(a)s(b)=1$ 且 $a,b\le X$ 的无平方因子正整数有序对 $(a,b)$ 的个数。这与原题中的两组有限素数集一一对应，允许一开始两组有交集。交换两组按不同顺序计数。

**定理。** 对每个正整数 $X$，有显式估计

$$
C(X)\le 2^{80}\bigl(\lfloor\log_2 X\rfloor+52\bigr)^8 X^{47/48}.
\tag{1}
$$

Lean 证明的是把两边同时取 48 次幂的整数不等式。常数很大，重点是把 $X$ 的指数严格降到 1 以下。这个估计在小范围可能比平凡界弱。因而对任意 $\varepsilon>0$，也有 $C(X)\ll_\varepsilon X^{47/48+\varepsilon}$。这只是一个上界，它允许解的个数为零、为任意固定的正整数或者无穷大。

**关键想法。** 从 $b$ 拿走一个因子 $d$，便知道 $s(a)$ 模 $d^2$ 的值。把 $a$ 写成 $uv$，用柯西不等式把这个加法同余的计数，化为 $s(u)$ 与 $s(v)$ 各自的同余碰撞数。若 $s(u)$ 和 $s(w)$ 模 $d^2$ 相同且 $u\ne w$，整数

$$
\Delta(u,w)=u^* w-u w^*
$$

非零且含有平方因子 $d^2$。当 $d$ 比较大时，写 $\Delta=m d^2$ 只需要考虑很少的 $m$。对每个 $m$，用平方筛估计 $m\Delta$ 为平方的情形。此时筛面对两个独立的变量 $u,w$，可以直接使用有限域上的二次特征和。最后对两个辅助素数取平均，把同余碰撞转化为一个整数的不同素因子个数。筛的作用对象是**两个分数之差的分子**。

### 记号与基础同余

以下 $F\lesssim G$ 指 $F\ll G\log^{O(1)}(2X)$。指数和隐常数均为绝对常数，只做有限次此类估计。一个正整数的素因子数至多为它的以 2 为底的对数，所以 $s(n)\le\log_2 n$。

对 $p\mid n$，有 $n^*\equiv n/p\not\equiv0\pmod p$。所以 $s(n)$ 的既约分母恰为 $n$，并且 $s$ 在无平方因子正整数上是单射。特别地，每个解满足

$$
a^*=b,\qquad b^*=a,\qquad (a,b)=1.
$$

对 $p\mid b$ 有 $a=b^*\equiv b/p\pmod p$，故 $b\equiv pa\pmod {p^2}$。若 $d\mid b$，由中国剩余定理有一个仅取决于 $d$ 的剩余类 $c_d$ 满足

$$
s(a)\equiv c_d\pmod {d^2},\qquad c_d\equiv p\pmod {p^2}\quad(p\mid d).
\tag{2}
$$

分数同余总要求分母与模数互素。另有常用的实数间距事实。若 $a_0\mid a$、$b_0\mid b$ 且至少有一个真因子，则

$$
\frac1{a_0b_0}\le 1-s(a_0)s(b_0)
 =\sum_{\substack{p\mid a,\ q\mid b\\p\nmid a_0\ \text{或}\ q\nmid b_0}}\frac1{pq}.
\tag{3}
$$

左边用到右边为正数，乘以 $a_0 b_0$ 后为整数。若 $J\ge\max(\log_2 a,\log_2 b)$，则至少有一个未选的素因子 $\le J^2 a_0 b_0$，否则右边各项均小于 $1/(J^2 a_0 b_0)$，项数至多为 $J^2$。

## 二　行列式的平方筛

**引理 1。** 令 $\mathcal U$ 为 $[1,Y]$ 内任意一批不同的无平方因子正整数，$Y\ge2$，$m$ 为任意非零整数。则

$$
\#\{(u,w)\in\mathcal U^2 : u\ne w,\ m\Delta(u,w)\text{ 为整数平方}\}
 \ll Y^{3/2} \log^4(2Y).
\tag{4}
$$

此处的常数不依赖于 $m$ 的大小。下面特别说明这一点。

**证明。** 对每个奇素数 $p$ 记 $\chi_p$ 为二次特征，延拓取 $\chi_p(0)=0$。记 $s_p(u)=u^*/u\in\mathbb F_p$，规定分母为零时将该标签记成 $0$。置

$$
K_p(u,w)=\chi_p(m)\chi_p(u)\chi_p(w)\chi_p(s_p(u)-s_p(w)).
$$

若 $p\nmid uw$，则 $K_p(u,w)=\chi_p(m\Delta(u,w))$。如果 $p\mid uw$，则 $K_p=0$。先处理一个容易忽略的细节。为了得到对 $m$ 一致的结论，不能直接声称 $m$ 的不同素因子很少。将 $m$ 替换为保留符号的无平方因子部分 $m_0$，该替换不改变 $m\Delta$ 是否为平方。若存在所计的非对角项，则 $|m_0|$ 整除其 $|\Delta|$，故 $|m_0|\le Y^2\log_2 Y$。以下用 $m_0$ 代替 $m$。

取 $R=\lfloor\sqrt Y\rfloor$，$\mathcal P$ 为所有 $\le R$ 的奇素数，$L=|\mathcal P|$。由切比雪夫估计，对充分大的 $Y$ 有 $L\gg R/\log(2R)$。对任一被计数的 $(u,w)$，除去整除 $m_0uw\Delta$ 的 $O(\log(2Y))$ 个素数，余下各项 $K_p$ 都为 $1$，被除去的项为 $0$。因而被计数的对数至多为

$$
\frac{4}{L^2}\sum_{u,w\in\mathcal U}
   \left(\sum_{p\in\mathcal P}K_p(u,w)\right)^2.
\tag{5}
$$

这是非负的上界，可以把求和扩展到所有对。有限的小 $Y$ 被隐常数吸收。

### 两个辅助素数

先回顾一个初等恒等式。对奇素数 $p$ 有

$$
\sum_{t\in\mathbb F_p}\chi_p(t-i)\chi_p(t-j)
   =p\,\mathbf 1_{i=j}-1.
\tag{6}
$$

对角线显然。非对角线将 $t\ne j$ 映到 $(t-i)/(t-j)$，恰遍历除 $1$ 以外的所有域元素，而 $t=j$ 的项是零。这说明矩阵 $(\chi_p(t-i))_{t,i}$ 作用于任意实向量时，平方范数至多放大 $p$ 倍。直接展开即得

$$
\sum_t\left(\sum_i \chi_p(t-i)z_i\right)^2
   =p\sum_i z_i^2-\left(\sum_i z_i\right)^2 .
$$

对任意 $p,q$（可以相同），给 $u$ 标记 $t(u)=(s_p(u),s_q(u))$，在每个标签上放权重
$z_t=\sum_{u:t(u)=t}\chi_p(u)\chi_q(u)$。分别沿两坐标使用刚才的范数估计，再用柯西不等式，得到

$$
\left|\sum_{u,w\in\mathcal U}K_p(u,w)K_q(u,w)\right|
  \le \sqrt{pq}\sum_t z_t^2
  \le R\,\#\{(u,w):t(u)=t(w)\}.
\tag{7}
$$

式中 $\chi_p(m_0)\chi_q(m_0)$ 的绝对值至多为 $1$。最后一步把每个标签上的带符号和按人数上界。

### 为什么对素数对取平均有用

若 $u\ne w$，标签相同要求 $p,q$ 均整除 $uw\Delta(u,w)$，这个非零整数的绝对值至多为 $Y^4\log_2 Y$。所以每个非对角对只对 $O(\log^2(2Y))$ 个有序素数对起作用。对角对至多有 $Y$ 个，每个按 $L^2$ 计。将 (7) 代回 (5)，得到

$$
\ll RY+
          \frac{RY^2\log^2(2Y)}{L^2}
 \ll Y^{3/2}\log^4(2Y).
$$

这就证明了引理。$\square$

## 三　从平方筛到同余的平均碰撞数

对任意整数 $d\ge1$ 定义

$$
 E_d(Y)=\#\{1\le u,w\le Y:\ u,w\text{ 无平方因子},
       \ (uw,d)=1,\ s(u)\equiv s(w)\pmod{d^2}\}.
$$

**引理 2。** 对 $Y\ge2,D\ge1$ 有

$$
 \sum_{D\le d<2D} E_d(Y)
 \ll DY+\frac{Y^{7/2}}{D^2}\log^5(2Y).
\tag{8}
$$

**证明。** 对角项贡献至多 $2DY$。对非对角项，$d^2\mid\Delta(u,w)\ne0$，故唯一地写成 $\Delta=m d^2$，其中 $0<|m|\le Y^2\log_2 Y/D^2$。固定带符号的 $m$ 后，$m\Delta=(md)^2$ 为平方，且每个 $(u,w)$ 至多确定一个正整数 $d$。故对每个 $m$ 可直接使用引理 1，再对 $m$ 求和。这里没有额外乘一个可能的因子个数。$\square$

**引理 3。** 设 $U,V\ge2$。计数满足下述条件的三元组 $(u,v,d)$。两数 $u\le U,v\le V$ 无平方因子，$(uv,d)=1$，$D\le d<2D$，且 $s(u)+s(v)\equiv c_d\pmod {d^2}$，其中每个 $d$ 可以任意指定一个剩余类。三元组数至多为

$$
 \sqrt{\left(\sum_{D\le d<2D} E_d(U)\right)
       \left(\sum_{D\le d<2D} E_d(V)\right)}.
\tag{9}
$$

**证明。** 令 $r_{d,U}(t)$ 为 $s(u)\equiv t$ 在允许的 $u$ 中的出现次数。三元组数等于
$\sum_d\sum_{t\bmod d^2}r_{d,U}(t)r_{d,V}(c_d-t)$。对指标 $(d,t)$ 直接用柯西不等式，注意 $t\mapsto c_d-t$ 是双射。$\square$

在 (2) 中应用这个引理时，原来的 $a=uv$ 要求 $(u,v)=1$。证明上界时可以放宽至所有 $u,v$。我们只用三元组数去控制一个**非负**计数。每一个实际的三元组至多来自一个解，因为 $a=uv$ 确定 $b=a^*$。同一个解有多种分法只会造成上界中的重复。

## 四　不再固定和差的全体计数

以下给出和 Lean 证明一致的显式常数。令 $T\ge2$、$J\ge1$ 为整数，$16T^{48}\le 2^J$。我们先证明

$$
 C(T^{48}) \le 2^{33} J^8 T^{47}.
\tag{10}
$$

每一边素因子数至多为 $J$。每个 $a$ 至多确定一个 $b$，反之亦然。因此 $\min(a,b)<T^{19}$ 的情形至多贡献 $2T^{19}$。下面假设两边都达到这个门槛。

### 情形甲　存在一个可利用的大素因子

称 $p\mid a,d\mid b$ 为一组可用的选择，如果

$$
 T\le d,\qquad dT\le p .
\tag{11}
$$

反方向的选择也允许。按 $P\le p<2P$ 和 $W\le d<2W$ 分段，$P,W$ 都是 2 的幂。写 $a=kp$，给定 $k,d$ 后由 (2) 有

$$
 p^{-1}\equiv c_d-s(k)\pmod {d^2}.
$$

如果右边不是单位则无解，否则 $p$ 被限制在唯一的模 $d^2$ 剩余类。给出 $\lfloor p/d^2\rfloor$ 就唯一确定了 $p$。由 $T\le2W$、$WT\le2P$，每段中的解数至多为

$$
 \left\lfloor\frac{T^{48}}P\right\rfloor
 W\left(\left\lfloor\frac{2P}{W^2}\right\rfloor+1\right)
 \le6 T^{47}.
$$

每个尺度有至多 $J+1$ 种，连同两种方向一共至多 $12(J+1)^2T^{47}$。[Lean 证明](Large.lean)

### 情形乙　两方向都没有可用的选择

**此时所有素因子都不超过 $J^2T^4$。** 否则设 $p\mid a$ 超过这个值。由于 (11) 失败，$b$ 的每个素因子要么 $<T$，要么 $>p/T$。把其中所有 $<T$ 的素因子相乘，所得 $b_0<T$。理由是若达到 $T$，第一次达到它的前缀乘积小于 $T^2<p/T$，矛盾。由 $b>T$ 可取 $q\mid b$ 且 $q>p/T$。反方向同理，$a$ 中所有小素因子的乘积 $a_0<T$，其余都大于 $q/T>J^2T^2$。两边未选的素因子于是全大于 $J^2a_0b_0$，与 (3) 矛盾。[Lean 证明](Gap.lean)

将 $a$ 的素因子相乘到第一次达到 $T^{22}$，取所得乘积为 $u$，令 $v=a/u$。若 $a<T^{22}$ 则取 $u=1,v=a$。于是 $u,v\le J^2T^{26}$。同样从 $b$ 乘到第一次达到 $T^{19}$，得

$$
 T^{19}\le d\le J^2T^{23}.
$$

取 $r,s,W$ 为 2 的幂，满足 $r,s\ge3$，$u\le r^2\le16u$，$v\le s^2\le16v$，$W\le d<2W$。例如 $r=2^{2+\lfloor(\log_2 u)/2\rfloor}$。每个尺度仍然只有至多 $J+1$ 种。它们满足

$$
 r,s\le4JT^{13},\quad rs\le16T^{24},\quad
 T^{19}\le 2W,\quad W\le J^2T^{23},\quad r^2,s^2\le2^J.
\tag{12}
$$

[分解及取整的 Lean 证明](Scale.lean)

### 平方筛的显式版本

为了保留常数，取 $Y=r^2$，$\mathcal P$ 为至多 $r$ 的奇素数，$L=|\mathcal P|$。因 $r\ge3$ 故 $L\ge1$。用 [Mathlib 的切比雪夫下界](https://github.com/leanprover-community/mathlib4/blob/v4.31.0/Mathlib/NumberTheory/Chebyshev.lean) 有

$$
 r\log 2\le\pi(r)\log r + \log(r+1)
       \le ((L+2)J+1)\log2,
       \qquad r\le4JL.
$$

固定 $m\ne0$ 时，这里只需数 $\Delta(u,w)=m d^2$、$u\ne w$ 的有序对。对每对，坏素数都整除 $uw\Delta$，无须再把 $m$ 计入。事实上 $u^*\le u^2$，所以 $0<|uw\Delta|\le Y^5\le 2^{5J}$，坏素数至多 $K=5J$ 个。记有序对数为 $F_m$，由 (5) 至 (7) 得

$$
 F_m L^2\le4r(YL^2+Y^2 K^2).
$$

此式在 $2K>L$ 时也由 $F_m\le Y^2$ 直接成立。用 $Y=r^2\le16J^2L^2$ 得

$$
 F_m\le 1604 J^4rY.
$$

取 $\mathcal E(Y,W)=\sum_{W\le d<2W}E_d(Y)$。按引理 2 处理带符号商，得到

$$
 \mathcal E(r^2,W) W^2\le r^2(W^3+3208 J^5 r^5).
\tag{13}
$$

即便放宽 $E_d$ 为只检查 $d^2\mid\Delta$ 而不检查分母互素，(13) 仍成立。互素只用在把实际的分数同余放入这个更大的集合的时候。[平方筛](Sieve.lean)　[素数个数](Primes.lean)　[固定商](SquareBound.lean)　[可变平方因子](Energy.lean)

### 逐项核对指数

设这个区间内的解数为 $Z$。结合 (2)、(9) 和 (13)，置 $A=3208J^5$，得到

$$
 Z^2 W^4\le (rs)^2 (W^3+A r^5)(W^3+A s^5).
$$

展开右端并除以 $W^4$。由 (12)，第一项、两个交叉项和最后一项分别至多为

$$
\begin{aligned}
 (rs)^2 W^2 &\le 2^8 J^4 T^{48+46},\\
 (rs)^2 A r^5/W &\le 2^8\cdot3208\cdot4^5\cdot2\, J^{10}T^{48+65-19},\\
 (rs)^2 A s^5/W &\le 2^8\cdot3208\cdot4^5\cdot2\, J^{10}T^{48+65-19},\\
 A^2(rs)^7/W^4 &\le 3208^2\cdot16^7\cdot2^4\,J^{10}T^{168-76}.
\end{aligned}
$$

四项分别不超过 $2^{56}J^{10}T^{94}$，故 $Z\le 2^{29}J^5 T^{47}$。共有至多 $(J+1)^3$ 段。和情形甲、小乘积情形相加，得 (10)。[四项估计](BoxBound.lean)　[分段汇总](Smooth.lean)　[总计数](Total.lean)

最后令 $n=\lfloor\log_2 X\rfloor$、$T=2^{\lfloor n/48\rfloor+1}$、$J=n+52$。这样 $X\le T^{48}\le2^{48}X$，并有 $16T^{48}\le2^J$。由 (10) 得 (1)。$\square$　[主定理](Power.lean)

### 与算术导数的关系

无平方因子数的 $n^*$ 是通常的算术导数 $n'$。由既有的二周期结构定理，若 $n''=n\ne n'$，则 $n,n'$ 均无平方因子且互素。这里也给出一个直接论证。

若 $p$ 在 $n$ 中的指数为 $e\ge2$，写 $n=p^e r$，$(p,r)=1$。若 $p\nmid e$，则 $v_p(n')=e-1$。若同时 $p\nmid(e-1)$，第二次求导后指数降至 $e-2$，矛盾。其余情形均有 $e\ge p$。如果 $n$ 或 $n'$ 有因子 $p^p$，则该数的导数至少为它本身，并且导数也含 $p^p$，于是第二次求导也不减小，和真二周期矛盾。由此两者均无平方因子。反过来，从 $a^*=b,b^*=a$ 即得到真二周期，因为二者互素且 $a=b=1$ 不可行。若只要求 $n\le X$，则 $n'\le X\log_2 X$，所以同样得到

$$
 \#\{n\le X:n''=n\ne n'\}
 \ll X^{47/48}\log^{O(1)}(2X).
$$

## 五　研究定位和复核范围

- 算术导数的基本结构见 [Ufnarovski 和 Åhlander，2003](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf)。平方筛见 [Heath-Brown，1984](https://doi.org/10.1007/BF01475576)。
- [Bonfioli 的论文固定版本](https://github.com/ElVec1o/erdos307/blob/07ad490e900395fb74041c32edd9ac84f94a0692/paper/erdos307.tex) 已把平方筛、分式标签和二次特征核用于相关问题，特别是文中的 `Kernel norm` 命题。他讨论的平方条件涉及 $n'-2n$，其带符号的单变量和不宜直接拆开。这里在平方筛之前先用柯西不等式引入两个独立变量，在 $\Delta(u,w)$ 上应用筛。本文没有证明他提出的单变量特征和估计。
- [Phillips 的因子区间和模平方估计 C62、C63](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/two-cycles/WINDOW.md) 给出了相应的局部同余和大素数计数方法。[C80 的定理 2](https://github.com/duggiephresh/erdos-307/blob/8684231efa43390e5974866c1242655557e4d03b/two-cycles/density-below-2/NOTE.md) 对任意固定 $c<2$ 给出 $X\exp(-(c+o(1))\sqrt{\log X\log\log X})$ 的上界。上界 (1) 在渐近意义下更强。不能据此断言在某个具体数值范围内就已更强。此处仅与所引版本比较，不作优先权主张。
- 本地写作和证明探索由 AI 辅助完成。此为研究草稿，尚未经同行评审。此处保留早期推导。

### 核验记录

- [Power.lean](Power.lean) 中的 `mem_solutions` 给出被计数集合的精确定义。`power_saving` 的假设只有两组都是素数集、倒数和相乘为 1、两边乘积至多为 $X$、$X>0$。`all_solutions` 是所有有序解的整数幂不等式。没有把任何计算枚举或原题无解作为公理。
- 本机用了 Lean 4.31.0 及 Mathlib 4.31.0，从 19 个源码文件重新编译，随后在新进程中执行 `leanchecker -v Power` 和 `leanchecker -v --fresh Power`。三条入口定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[核验日志](evidence/verification.log)
- 这项机器核验覆盖原题素数集版本的 (1)，包括其显式常数、下取整和所有 $X\ge1$ 的情形。文中额外介绍的引理 1 对一般平方的扩展、二周期与普通算术导数的转换、文献定位和渐近记号的解读，均应按手写数学和文献判断审读。
- [独立整数复算](regression.py) 验证了 4,775 次局部余数、24,962 次有限域相关恒等式、1,620 次双素数估计、80,284 个非对角同余事件和 800 个计数分组。后者有 792 个非零样本。不存在先假设一个真实解再检验它的循环推理。[复算日志](evidence/regression.log)
- [负向测试](controls.sh) 在独立副本中分别改动相关和的常数符号、平方因子指数、目标余数、最终上界指数和题目要求的等式，五次均被拒绝。[负向测试日志](evidence/controls.log) 这测试的是原证明是否依赖这些输入，不说明变更后的命题都是假的。

本机在 `power` 目录运行 `./check.sh`。独立解压复核时，进入同名目录，使用 `lake update`、`lake exe cache get`、`USE_LAKE=1 ./check.sh`。独立测试用 `python3 -B regression.py` 和 `./controls.sh`。原机核验复用了已经安装的 Mathlib 依赖。

