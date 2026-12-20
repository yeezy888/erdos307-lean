# 算术导数加整数倍后成为平方的计数

2026 年 12 月 16 日　|　Erdős 第 307 题研究笔记　|　[原题](https://www.erdosproblems.com/307)　|　[Lean 主文件](Layers.lean)　|　[核验记录](evidence/verification.log)

**两个必要条件各自都只有稀疏的一批候选。** 下面给出无条件的幂次上界及完整证明。它没有排除所有候选，也没有给出原题的一个解。本文用 $X$ 限制合并后的乘积 $ab$，请与限制 $a,b$ 分别不超过 $X$ 的全体解定理区分。

## 一　两个平方条件

对无平方因子的正整数 $n$ 记 $s(n)=\sum_{p\mid n}1/p$，$n'=n\,s(n)$，约定 $1'=0$。字母 $p$ 只取素数。对 $X\ge1$ 和整数 $c$，记 $F_c(X)$ 为满足

$$
n\le X,\qquad n'+cn=z^2,\qquad z\in\mathbb Z_{>0}
$$

的无平方因子正整数个数，唯独当 $c=0$ 时去掉所有素数。因为 $p'=1$，此时若把素数也计入，所求的幂次节省就不可能成立。

**定理。** 取正整数 $X$ 并令 $J=\lfloor\log_2 X\rfloor+13$。对所有 $|c|\le J$，有

$$
F_c(X)\le 2^{25} J^6 X^{5/6}.
\tag{1}
$$

主文件中的 `E307.PS.all_layers` 证明了两边同时取六次幂后的整数不等式。这个界在渐近意义上有用，常数没有优化。举例说，$130=2\cdot 5\cdot 13$，$130'=65+26+10=101$，所以 $130'+2\cdot130=19^2$，但 $130'-2\cdot130<0$。

### 与原问题的关系

设 $a,b$ 分别为两组素数的乘积，$s(a)s(b)=1$。对任意 $p\mid a$，有 $a'\equiv a/p\not\equiv0\pmod p$，故 $(a',a)=1$。两个既约分数互为倒数，所以 $a'=b,\ b'=a$，两组没有公共素数，且 $a\ne b$。令 $n=ab$，由乘法法则得

$$
n'=a'b+ab'=a^2+b^2,\qquad
n'-2n=(a-b)^2,\quad n'+2n=(a+b)^2.
\tag{2}
$$

两式都是正平方。这一步由 `forced_layers` 形式化。定理对每个符号分别有效，没有将两个条件当作独立事件相乘。

## 二　长方形上的平方筛

先取整数 $T\ge3,\ J\ge1$，要求 $2T^6\le2^J$。取 $1\le U,V\le2^J$，令 $F$ 表示下列有序对的数量。$u\le U$ 和 $v\le V$ 分别是无平方因子的正整数，并且

$$
B_c(u,v)=u'v+uv'+cuv=z^2,\qquad 0<z\le 2^{3J}.
$$

**这里允许 $u,v$ 有公因子。** 当它们互素时 $B_c(u,v)=(uv)'+cuv$。先把满足平方条件的数映入这个长方形，再取筛的二次矩。这样增加的项非负，后续每个含正负号的特征和都会在完整的长方形上出现。整个过程无须拆分一个已经带符号的和。

取辅助素数集合 $\mathcal P=\{p:3\le p\le T\}$，令 $L=|\mathcal P|$，$K=5J$。由初等的切比雪夫估计有 $L>0$ 和 $T\le 4JL$，见 [Primes.lean](Primes.lean)。目标是证明

$$
F L^2\le 2T\big((U+V)L^2+2UVK^2\big).
\tag{3}
$$

### 检测正平方

写 $\chi_p$ 为模 $p$ 的二次特征，在零处取零。令 $s_p(u)=u'/u\bmod p$，若 $p\mid u$ 则置零。定义

$$
\eta_p(u,v)=\chi_p(u)\chi_p(v)
\chi_p(s_p(u)+s_p(v)+c).
$$

若 $B_c(u,v)=z^2$，则 $\eta_p=1$ 对所有 $p\nmid uvz$ 成立，其余取零。由于 $0<uvz\le 2^{5J}$，例外至多 $K$ 个。若 $L\ge2K$，就有

$$
F L^2\le4 \sum_{u,v}\left(\sum_{p\in\mathcal P}\eta_p(u,v)\right)^2,
\tag{4}
$$

右端遍历完整长方形中的无平方因子数对。若 $L<2K$，直接用 $F\le UV$ 即得 (3)。

### 有限域算子和相同标签的数对

对每对辅助素数 $p,q$，在 $\mathbb F_p\times\mathbb F_q$ 上用矩阵

$$
M(x,y)=\chi_p(x_1-y_1)\chi_q(x_2-y_2).
$$

标准相关恒等式为 $\sum_t\chi_p(t-i)\chi_p(t-j)=p\,\mathbf 1_{i=j}-1$。当 $i\ne j$，去掉 $t=j$ 后作分式线性代换 $(t-i)/(t-j)$ 即得。单个矩阵的格拉姆矩阵为 $pI-\mathbf 1\mathbf 1^{\mathsf T}$，故其二范数至多 $\sqrt p$。对两个坐标依次应用，可知 $M$ 的算子范数至多 $\sqrt{pq}\le T$。即使 $p=q$，仍用两个坐标，所以此结论照样适用。

以 $(s_p(u),s_q(u))$ 为左标签，$(-c-s_p(v),-c-s_q(v))$ 为右标签。每个标签累加权重 $\chi_p(w)\chi_q(w)$，其中 $w$ 是相应的 $u$ 或 $v$。左侧权重向量的平方范数至多等于具有相同标签的有序对数 $E_{pq}(U)$，右侧至多为 $E_{pq}(V)$，因为平移和取反不改变相等关系。于是

$$
\begin{aligned}
2UV \sum_{u,v}\eta_p(u,v)\eta_q(u,v)
 &\le 2UV T\sqrt{E_{pq}(U)E_{pq}(V)}\\
 &\le T\big(V^2 E_{pq}(U)+U^2E_{pq}(V)\big).
\end{aligned}
\tag{5}
$$

对 $u\ne w$，若 $s_p(u)=s_p(w)$，则 $p\mid uw(u'w-uw')$。由既约分母唯一性，$u'w-uw'\ne0$。若 $u,w\le U$，则 $u'\le u^2,\ w'\le w^2$，故该非零整数的绝对值至多 $U^5\le2^{5J}$。能出现相同标签的有序素数对至多 $K^2$ 个。对角项逐一保留，得到

$$
\sum_{p,q\in\mathcal P}E_{pq}(U)\le U L^2+U^2K^2.
\tag{6}
$$

对 $V$ 同理。将 (5) 与 (6) 代入 (4) 就得到 (3)，没有假设各个特征和分别出现平方根抵消。

## 三　切分整数并处理单个大素因子

考虑 $n\le T^6$，$|c|\le J$。因为 $n'\le Jn$，若 $n'+cn=z^2$ 且 $z>0$，则 $z\le 2JT^3\le2^{3J}$。

**情形 A。** 存在 $p\mid n$ 大于 $T^4$。写成 $n=up$，有 $u\le T^2$ 且

$$
z^2=(u'+cu)p+u.
\tag{7}
$$

若 $u>1$，由 $(u',u)=1$ 得 $u'+cu\ne0$。若 $u=1$，只需 $c\ne0$，这正是去掉 $c=0$ 时素数的原因。所以 $(u,z)$ 唯一决定 $p$，此情形至多有 $2JT^5$ 个 $n$。

**情形 B。** 每个 $p\mid n$ 都不超过 $T^4$。总能写成 $n=uv$ 且 $u,v\le T^4$。若 $n<T^2$，取 $u=1$。若有素因子在 $[T^2,T^4]$ 内，取它作 $u$。其余情况下逐个乘入小于 $T^2$ 的素因子，到第一次达到 $T^2$ 为止。此时 $T^2\le u\le T^4$，故 $v\le T^4$。

用二的幂 $U,V$ 分别覆盖 $U/2\le u<U$ 和 $V/2\le v<V$。只需至多 $(J+1)^2$ 对参数，且 $U,V\le 2T^4$，$UV\le4T^6$。可以为每个 $n$ 选一次分解，不同 $n$ 不会对应同一数对。扩大为完整长方形后，用 (3) 和 $T\le4JL$ 得

$$
F\le 2T\left(4T^4+8T^6(5J)^2/L^2\right)
\le6408J^4T^5.
\tag{8}
$$

## 四　汇总和取整

由上述两种情形，

$$
F_c(T^6)\le 2JT^5+(J+1)^2\cdot6408J^4T^5
\le 2^{15}J^6 T^5.
$$

对指定的 $X$，取 $h=\lfloor\log_2X\rfloor,\ J=h+13,\ T=2^{\lfloor h/6\rfloor+2}$，则 $X\le T^6\le2^{12}X$ 并且 $2T^6\le2^J$。利用单调性就得到 (1)。

**这一步还缺什么。** 即便能证明 $F_{-2}(X)\ll X^{1/2+\varepsilon}$，也仍然需要同时利用两个平方根与质因子分组之间的关系，才能判断原题是否有解。这里的估计尚未达到该指数。

## 五　核验和出处

- 原始定义、两种符号、一般整数平移及原题推论见 [Layers.lean](Layers.lean)。主要估计见 [LayerSymbols.lean](LayerSymbols.lean)、[RectSieve.lean](RectSieve.lean)、[LayerBox.lean](LayerBox.lean)、[LayerSmall.lean](LayerSmall.lean)、[LayerLarge.lean](LayerLarge.lean)。从素数集合到乘积的唯一性见 [Heights.lean](Heights.lean)。
- 在 Lean 4.31.0 与相应 Mathlib 环境下，[检查脚本](check.sh) 逐个编译 21 个模块，再用 `leanchecker` 和 `leanchecker --fresh` 重放，六条顶层声明仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[五次故意改错](evidence/controls.log) 均未通过原证明。独立解压后可运行 `lake update`、`lake exe cache get`、`USE_LAKE=1 bash check.sh`、`USE_LAKE=1 bash controls.sh` 和 `python3 independent.py`。首次获取依赖需要网络。
- [独立算例](evidence/independent.log) 核对了不超过一百万的 607,926 个无平方因子正整数以及长方形不等式。加二有 251 个命中，减二有 0 个。小范围内连 $s(n)>2$ 都做不到，减号的零计数没有排除更大的解。另用前 59 个素数的乘积等测试减号为正时的特征计算，不假定其为平方。算例只用于排错。
- Vico Bonfioli 的 [研究手稿](https://github.com/ElVec1o/erdos307/blob/07ad490e900395fb74041c32edd9ac84f94a0692/paper/erdos307.tex) 中 `prop:condrate` 已研究这两个平方条件的稀疏性，`thm:condpower` 讨论额外特征和假设下的幂次界，并分析了分解权重和不平衡因子的障碍。本文先扩大非负计数，再展开平方筛，对异常大素因子用 (7) 单独编码。我们未证明该手稿中更强的逐项特征和假设，也不主张首创性。平方筛的经典出处是 [D. R. Heath-Brown, 1984](https://doi.org/10.1007/BF01475576)。
- 此稿及形式化由 AI 在本地研究过程中完成，尚未经过外部同行评议。Lean 核验的是源码中陈述的定理。文献比较、自然语言阐释与研究判断仍需人工复核。

