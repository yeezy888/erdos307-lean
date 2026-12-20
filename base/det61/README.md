# 59 项的整数差与 61 项的高度

2026 年 12 月 16 日　·　Lean 4.31.0、Mathlib v4.31.0

[结论入口 Height300.lean](Height300.lean)　·　[完整核验脚本](../check-det61.sh)　·　[证书生成器](generate.py)　·　[核验记录](evidence/replay.log)

本文只研究 [Erdős 第 307 题](https://www.erdosproblems.com/307) 的原方程。高度 $10^{300}$ 这一数值来自合作者的《六十一项的乘积上界》。这里采用一种不同的整数证书，加入 59 项的统一间隔和对删项同余的推论。所有结论均有 Lean 源文件，定理不以任何外部搜索结果为前提。本项目另有依赖外部搜索的 $10^{259}$ 上界。下面的高度结论改善的是本地原先由 Lean 单独核验的 $10^{346}$。

## 1　结论

对有限素数集 $T$，记 $D(T)=\prod_{p\in T}p,\ S(T)=\sum_{p\in T}1/p,\ N(T)=D(T)S(T)$。空集的乘积为 1、和为 0。合作者用 $D(n)$ 表示整数 $n$ 的算术导数，在本节对应 $N(T)$。

1. 若 $G,H$ 不交、共有 **59 项**，并且 $S(G)S(H)\le1$，则
   $$D(G\cup H)\,[1-S(G)S(H)]>10^{41}.$$
   这里没有假设 $G,H$ 可以补成原题的解。右边是清掉分母后的整数差下界。见 `E307.gap59`、`E307.gap59_rat`。
2. 若 $S(P)S(Q)=1$ 且 $|P\cup Q|=61$，则
   $$D(P\cup Q)<10^{300}.$$
   见 `E307.height300`。
3. 在第 2 条的假设下，任取 $p\in P,q\in Q$，记 $C=D(P\setminus\{p\})D(Q\setminus\{q\})$。则
   $$C\nmid p+q,\qquad C\nmid |p-q|.$$
   更强地，对 $1\le r,s\le13$，$C\nmid rp+sq$，且 $rp\equiv sq\pmod C$ 只能是整数等式 $rp=sq$。保留等式例外很重要，例如 $p,q$ 同时较小时可取 $r=q,s=p$。见 `E307.no_signed61`、`E307.no_short61`。

这些结论没有排除所有 61 项解，也不允许把项数换成任意大整数。

## 2　把所有 59 项的分组放进同一个平方方程

记 $W=G\cup H$，$a=D(G), b=D(H),c=N(G), d=N(H)$，设
$$C=ab,\quad U=N(W)=cb+ad,\qquad K=C-cd,\qquad t=|cb-ad|.$$
则
$$t^2+4C^2=U^2+4CK.\tag{1}$$

假设 $0\le K\le B=10^{41}$。由 $U^2\ge4C(C-K)$ 得 $U\ge2(C-K)$。又 59 个不同素数中至少 51 个不小于 23，所以 $C\ge23^{51}\ge B\cdot10^{18}$。因此
$$S(W)=U/C\ge2-2/10^{18}.\tag{2}$$

小于 277 的 58 个素数的倒数和小于 $1.998741$。若 $W$ 有一项不小于 800，则总和小于 $1.998741+1/800$，违背 (2)。只需考虑小于 800 的素数。令 $Z$ 是候选列表的乘积，每个 $p$ 赋权 $Z/p$。在按升序排列的列表中，对每个数分别取与不取。当前重量加上还需的最前若干项都达不到 (2) 时，可以剪去整个分支。其余叶子用 $C$ 和加权和精确恢复 $U$，共得到 49,961 个集合。

[Coverage.lean](Coverage.lean) 证明剪枝有效，并在证明中核验每个叶子所需的证书。[Collect.lean](Collect.lean) 证明 (2)、覆盖范围和权重转换。这里不需要在程序外假定候选集合的个数。

## 3　第一种证书排除小的 $K$

对每个叶子，令 $\Delta=U^2-4C^2$。程序逐个确认
$$0<C\le10^{114},\quad 0\le\Delta\le(4C)^2,\quad 0<X=\lfloor\sqrt\Delta\rfloor,\quad
\Delta+4CB<(X+T)^2.$$
如果 (1) 在 $0\le K\le B$ 成立，则 $t=X+z$，其中 $0\le z\le T$。设 $M=4C,\ H_0=M^2,\ f=X^2+H_0-\Delta,\ e=2X$，有
$$F(z)=f+ez+z^2=H_0+MK.$$
于是任意整数 $u,v,r$ 给出的四次式
$$R(z)=rF(z)^2+M(u+vz)F(z)=\sum_{i=0}^4 c_i z^i$$
都满足 $H_0\mid R(z)$。记 $\rho(y)$ 为 $y$ 到最近的 $H_0$ 的倍数的距离。若能找到一行使
$$\rho(c_0)>\sum_{i=1}^4\rho(c_i)T^i,\tag{3}$$
利用模 $H_0$ 的三角不等式即得矛盾。这一短证可同时排除一个集合的所有分组。

Python 用格基约化找 $u,v,r$。以 $F(z)$ 的常数项减去 $H_0$ 不影响模 $H_0$ 的结果。搜索使用多项式 $H_0,H_0 z,MF,MzF,F^2$，对非恒定列乘 $16T^i$。只有 (3) 进入证明，约化质量和最短性都无关。[Radius.lean](Radius.lean) 用自然数的模等式证明三角不等式及四次式，[LocalGap.lean](LocalGap.lean) 证明整数根的范围。汇总见 [Gap.lean](Gap.lean)。

## 4　第二种证书同时利用因数

在满足 (2) 的叶子上再证明一条不等式。令
$$L=\lfloor11 C^2/10^{151}\rfloor+1,\quad G_0=\lfloor L/B\rfloor,\quad
E=G_0+\lfloor2CL/X\rfloor+1.$$
对 (1) 来自的分组，$g$ 取 $a,b$ 任一者。断言
$$gK>L.\tag{4}$$

反设 $gK\le L$。现在已知 $K>B$，故 $g\le G_0$。由 $(X+z)^2=\Delta+4CK$ 和 $\Delta<(X+1)^2$ 得 $Xz\le X+2CK$，从而 $gz\le E$。又因 $U+t$ 与 $U-t$ 是 $2cb,2ad$，对 $V=U+X$ 或 $U-X$ 中的一个，必存在非负整数 $y$ 使
$$g\mid C,\qquad |gV-2Cy|\le E.\tag{5}$$

分别对两个符号寻找正数 $w>1$，令 $b_0=\lfloor(Vw+C)/(2C)\rfloor$，选择 $v$ 使 $b_0 v\equiv1\bmod w$。三角不等式给
$$|g b_0-wy|\le J=\left\lfloor\frac{G_0|wV-2Cb_0|+Ew}{2C}\right\rfloor.$$
所以只需枚举 $0\le i\le J$，在每类 $g\equiv \pm iv\bmod w$ 中逐一测试 $0<g\le G_0$ 的成员是否整除 $C$。两个符号都没有命中。共检查 1,137,542 个含越界值或重复值的位置，计数见[生成日志](evidence/generate.log)。[Period.lean](Period.lean) 证明这一检验的完备性，[Checks.lean](Checks.lean) 列出所有实际检查。

## 5　从整数差得到 61 项的高度

原方程两边都是既约分数，故 $D(P)=N(Q),D(Q)=N(P)$ 且 $P,Q$ 不交。由最小 66 个素数的倒数和小于 $2.0259$ 得两个倒数和均小于 $6/5$。

设 $p_0<q_0$ 为全体最大的两枚素数，删去后得到 $W$。[主文件](../Erdos307.lean) 的 `prepare61` 给 $D(W)\le10^{124}$，且总乘积 $M_0$ 小于 $10^{183}$ 或满足
$$5\cdot210^2 M_0\le 6(D(W)p_0)^2.$$
所以 $p_0<10^{18}$ 时高度已足够。否则由删项前总倒数和至少为 2 知 (2) 成立。若两枚都在一边，则另一边的乘积不超过 $D(W)$，结合 $6/5$ 的比值界也已足够。

其余情况设 $P=G\cup\{p\},Q=H\cup\{q\}$，其中 $\{p,q\}=\{p_0,q_0\}$，交换两边保证 $a\le b$。令 $A=ap,\ B'=bq$。由
$$pc+a=bq,\qquad qd+b=ap$$
得 $K>0,\ Kp=b^2+ad,\ Kq=a^2+bc$。因 $a^2\le C\le10^{114}$，有 $a\le10^{57}$。再用 $d\le2b$，得到
$$AKa=C^2+a^3d,\qquad a^3d\le 2Ca^2\le10^{133}aK.$$
由 (4) 知 $11C^2\le10^{151}aK$。因此 $11A\le10^{151}+11\cdot10^{133}$，推出 $A\le0.91\cdot10^{150}$，从而
$$M_0=AB'\le(6/5)A^2<10^{300}.$$
详见 [HeightCore.lean](HeightCore.lean)。

## 6　删项同余的排除

现在 $p,q$ 可为两边任意一项，仍设 $a\le b$。由第 1 条得 $K>10^{41}$。若 $ab\mid rp+sq$，或 $rp\equiv sq\bmod ab$ 而 $rp\ne sq$，则 $ab\le13(p+q)$。于是
$$abK\le13(b^2+a^2+ad+bc)\le13(b^2+5ab).$$
因此 $aK\le13b+65a$。用 $K>10^{41}$ 先得 $65a\le b$，再得 $aK\le14b,\ b\ge 7\cdot10^{39}a$。$Kp\ge b^2$ 给 $p\ge1000$，故主文件的 `tail_side61` 给 $a\ge210$。

由高度和两边比值知 $ap\le 2\cdot10^{150}$ 且 $q\le2p$。所以 $a^2b\le 39ap\le78\cdot10^{150}$，进而 $a\le 3\cdot10^{37}$。用 $c\le2a$ 可得
$$rK+sac\le13K+13ac<b.$$

最后由 $p(ac)+Kq=b(aq+c)$ 及 $(p,b)=1$，和的整除推出 $rK\equiv sac\bmod b$，差的整除推出 $rK+sac\equiv0\bmod b$。后者立即矛盾，前者迫使 $rK=sac$。但 $(K,a)=1$ 由 $Kp=b^2+ad$ 得，故 $a\mid r$，与 $a\ge210>13$ 矛盾。见 [Deletion](Deletion.lean)、[Short](Short.lean)、[ModPair](ModPair.lean) 及 [Signed](Signed.lean)。

## 7　复算办法

在项目根目录运行 `./check-det61.sh`。本机复用已有工具链，在别处先安装 `lean-toolchain` 指定的版本，执行 `lake update` 和 `lake exe cache get`，再执行 `USE_LAKE=1 ./check-det61.sh`。默认重建主文件及全部模块，随后从空环境重放。机器内存紧张时可设置 `JOBS=1`。旧的编译产物和 Python 环境均不属于证明输入。

8 个 `Data*.lean` 文件给出压紧的整数建议值，Lean 用 `decide +kernel` 重做判断。每组 2048 位，从低位起是 $X,T,u,v,r,w_+,v_+,w_-,v_-$，各自占 $384,160,384,384,192,136,136,136,136$ 位。想单独复算这些建议值时，可用 Python 和 `python-flint==0.9.0` 运行 `python3 -B det61/generate.py`。不同版本的格基约化可能给出不同的可用行，逐字一致性不属于 Lean 证明的要求。额外参数 `--write` 会重写数据文件，常规检查不需要使用。


本机还完成了[逐字复算](evidence/regenerate.log)和[反向测试](evidence/controls.log)。运行主检查后，执行 `bash det61/controls.sh`。脚本把第一段的副本写在 `build/detverify`，先核验原段，再翻转最低位和移走一份 2048 位的见证。后两次均在实际的布尔判定处失败。
