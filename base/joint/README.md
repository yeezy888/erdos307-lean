> 先看 [统一删项定理](Two.lean) 及 [核验日志](evidence/replay-joint.log)。此处详述差整除的补证。和整除见 [另一篇笔记](和的整除.md)。

# 合作者删项递降的补证

2026 年 12 月 16 日，本地讨论稿。

这份补证接续两位作者早期笔记《删去两个素数后的递降》第四至七节。原有递降、偶数下标的排除、关于 $x+2$ 的同余和奇平方参数的排除都归原材料。本文只处理原题中的一个附加条件。未作发表或首创性判断。

**结论。** 若原题有解，两边乘积分别为 $A=ap,\ B=bq$，其中 $p,q$ 是各自一边的素数，$p<q$，且

$$ab\mid q-p,$$

那么这组解的素数总数严格超过 $10^{500}$。特别地，任何不超过这个项数的解，对每一对相反两边的素数都必须违反该整除式。

原题并不保证能找到这样的 $p,q$。这里不能推出原题的无条件下界是 $10^{500}$。

## 1. 递降后还有什么条件

这一节沿用合作者的记号。对无平方因子的正整数 $s$，记 $D(s)=\sum_{\ell\mid s,\ \ell\ \mathrm{prime}}s/\ell$，$S(s)=D(s)/s$。对原题的解有 $D(A)=B,D(B)=A$。从
$pD(a)+a=bq,\ qD(b)+b=ap$
知 $ab\mid q-p$ 等价于 $D(a)\equiv b\bmod a$ 和 $D(b)\equiv a\bmod b$ 同时成立。

用合作者的递降及对终点的分类，剩下的候选必须满足以下条件。令 $x\ge1,\ r=x+2$，从 $(1,1)$ 开始，每步先把 $b$ 换成 $b+xa$，再把 $a$ 换成 $a+b_{\rm new}$。做 $2k-1$ 步，$k\ge2$。用递推数列
$$U_0=0,\quad U_1=1,\quad U_{j+2}=r U_{j+1}-U_j$$
写成
$$N=2k,\quad a=U_N,\quad h=U_{N-1},\quad b=a-h.$$
此时 $ab$ 无平方因子，
$$D(a)=xa+b,\qquad D(b)=h,\qquad
p=b^2+ah,\qquad q=(x+1)a^2+1.$$
$p,q$ 都应为素数。$x=1$ 已由原材料第七节排除。$r=U_2$ 整除 $a$，因此 $x=2,6$ 也已排除。

## 2. 下标的每个因数都给出一个同余

**第一族。** 若 $d\mid N$，则
$$\boxed{(N/d)D(U_d)\equiv -U_{d-1}\pmod{U_d}}.$$

取 $T=\left(\begin{smallmatrix} r&-1\\1&0\end{smallmatrix}\right)$，有 $T^d=U_dT-U_{d-1}I$。记 $z=-U_{d-1},\ L=N/d$。展开 $(zI+U_dT)^L$ 到模 $U_d^2$，比较左下角及右下角，得到
$$a/U_d\equiv Lz^{L-1},\qquad b\equiv z^L\pmod{U_d}.$$
其中 $U_d\mid a$ 且 $\gcd(U_d,z)=1$。将 $D(a)=(a/U_d)D(U_d)+U_dD(a/U_d)$ 模 $U_d$ 化简即可。取 $d=2$ 就是合作者的 $kD(r)\equiv-1\bmod r$。

**第二族。** 令 $M=2N-1$。对 $d\mid M$ 置
$$B_d=U_{(d+1)/2}-U_{(d-1)/2},\qquad H_d=U_{(d-1)/2}.$$
有 $B_M=b,\ H_M=h$，并且
$$\boxed{(M/d)D(B_d)\equiv H_d\pmod{B_d}}.$$

证明时在 $\mathbb Z[\alpha]$ 中计算，$\alpha$ 为 $X^2-rX+1$ 的大于 1 的根。它是单位，$1,\alpha$ 是这个环的整基底，意思是每个元素都有唯一的整数线性表示。由递推
$$\alpha^j=U_j\alpha-U_{j-1},\qquad
(\alpha+1)B_d=\alpha^{-(d-1)/2}(\alpha^d+1).$$
设 $M/d=L=2u+1$。有 $\alpha^d\equiv-1\bmod B_d$，而
$$\frac{B_M}{B_d}=\alpha^{-du}\big((\alpha^d)^{L-1}-(\alpha^d)^{L-2}+\cdots-\alpha^d+1\big)
 \equiv(-1)^u L\pmod {B_d}.$$
右边的商式属于该环且是有理数，故为整数。再比较 $\alpha^{(M-1)/2}=(\alpha^d)^u\alpha^{(d-1)/2}$ 中 $\alpha$ 的系数，得 $H_M\equiv(-1)^uH_d\bmod B_d$。用 $D(b)=h$ 即得。此推导没有在模环中除以可能不可逆的 $\alpha+1$。

## 3. 先排除两个最小的剩余参数

**$x=3$。** $r=5$。第一族取 $d=2$，得 $k\equiv-1\bmod5$，故 $N\equiv8\bmod10$。模 101 时，$U_{10}=0,\ U_{11}=-1,\ U_8=5$，均由十步内的递推核对。故 $U_N^2\equiv25\bmod101$，从而 $101\mid q$。但 $N\ge4$ 时 $q>101$，矛盾。

**$x=4$。** $r=6$ 且 $D(6)=5$，第一族给出 $k\equiv1\bmod6$，所以 $N\equiv2\bmod12$ 且 $3\mid M$。第二族取 $d=3$，有 $B_3=5,H_3=1$，故 $M/3\equiv1\bmod5$。于是 $N\equiv2\bmod15$。模 31 时，$U_{15}=0,U_{16}=1$，故 $a\equiv6,h\equiv1,b\equiv5\bmod31$。这样 $31\mid p$，而 $p>31$。

上面两条还可用模表推广到同一递降分支的三个剩余类。下表的 $j$ 从 0 起算，对应 $2j+1$ 步，即 $k=j+1$。若 $\ell\mid a$，则 $\ell(xa+b)\equiv a\bmod \ell^2$。若 $\ell\mid b$，则 $\ell a\equiv b\bmod \ell^2$。它们都直接来自 $D(a),D(b)$ 的定义。按表中模数递推到一整周期，每个下标要么违反列出的提升同余，要么使一个大于 101 的待补数被给定小素数整除。

| 排除的 $x$ | $j$ 的一个周期 | 验证提升同余的位置 | 强制的整除 |
|---|---:|---|---|
| $3\bmod2525$ | 10 | $5\mid a$ | $101\mid q$ |
| $4\bmod6975$ | 30 | $3\mid a,\ 5\mid b$ | $31\mid p$ |
| $8\bmod28$ | 4 | $2\mid a$ | $7\mid p$ |

以上三个剩余类已经在 [Obstructions.lean](Obstructions.lean) 中从 [Branch](Recurrence.lean) 的明确前提出发做了 Lean 核验。$j$ 没有上界。两族一般同余和下节的显式素数估计使用纸面证明。递降和参数排除已加入本次的完整 Lean 工程。

## 4. 为什么这一分支至少要超过 $10^{500}$ 项

现在 $x=5$ 或 $x\ge7$。由 $a=rh-U_{N-2}<rh$ 及 $b<(r-1)h$，
$$S(a)+S(b)=x+1+\frac{h^2}{ab}>x+1+\frac{1}{(x+1)(x+2)}.$$

$x=5$ 时，$r=7$。模 2 的递推说明 $N$ 为 3 的倍数时 $U_3=48\mid U_N$，违背无平方因子。若 $N\equiv2\bmod3$，则 $b$ 为偶数，而 $b=5h+b_{\rm prev}>5h$ 与 $D(b)=h\ge b/2$ 冲突。故 $N\equiv1\bmod3$。由 $k\equiv-1\bmod7$ 及 $N$ 为偶数得 $N\equiv40\bmod42$。所以 $N,2N-1$ 均与 21 互素。

对素数 $\ell$，取最小正下标 $d_\ell$ 使 $\ell\mid U_{d_\ell}$。递推矩阵在模 $\ell$ 下可逆，且 $T^{d_\ell}$ 是非零数量矩阵，故 $U_t\equiv0\bmod\ell$ 当且仅当 $d_\ell\mid t$。又 $U_{2N-1}=U_N^2-U_{N-1}^2$ 是 $b$ 的倍数。于是 $d_\ell$ 被 3 或 7 整除时，$\ell$ 不能出现在 $ab$ 中。逐个递推核对至 281，得到 30 个不能出现的素数

$$2,3,13,17,19,23,29,31,53,61,71,79,83,97,107,109,137,167,173,181,197,211,223,227,229,239,241,257,271,281.$$

它们的倒数和大于 $1.30$。各自的 $d_\ell$ 在 [复算记录](evidence/check.log) 中。

令 $Y=10^{504}$。据 [Rosser 与 Schoenfeld 1962，定理 5 和推论，第 70 页](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7)，使用略放宽的界
$$\sum_{\ell\le Y,\ \ell\ {\rm prime}}1/\ell
 <\log\log Y+B+1/\log Y <7.057+0.262+0.001=7.320.$$
这里 $B$ 的级数见同文第 65 页式 (2.7)。取前 10000 项调和和减 $\log 10000$ 上界欧拉常数，再用不超过 2000 的素数、每个对数级数到 20 次幂，可由有理数运算得到 $B<0.262$。

假设 $ab$ 的素因子至多 $10^{500}$ 个。大于 $Y$ 的项总和至多 $10^{-4}$。若 $x=5$，就有 $S(a)+S(b)<7.320-1.30+0.0001<6+1/42$，矛盾。若 $x\ge7$，直接有 $S(a)+S(b)<7.3201<8$，也矛盾。此处只计 $ab$，还没用到另加的 $p,q$。

## 5. 如何复算

在 verification 目录运行 `python3 joint/check.py` 校验模表、30 个首次为零的下标、倒数和和常数计算。运行 `./check-joint.sh` 从删项假设开始重放全部递降和参数限制。脚本不把外部程序输出当成 Lean 公理。未重新核验合作者的全部计算日志，也不把附加条件 $ab\mid q-p$ 当作原题前提。
