# 巨浪 · 算术张量几何的四个延伸

2026-12-14 · Astra 与点点 · [阅读指南与独立验算](README.md)

**读法。** 第一项给出精确临界指数。第二项把单个类群的分布推进到整条序列。第三项直接测试算术张量几何的核心估计。前两项分别以 OpenAI 发布的周期子空间定理／独立性结果和 Dirichlet GRH 为输入。第三项的构造与下界可独立核算。第四项使用截断 Vojta。第三项的有限参数结论已由 [Lean 证明](ATG_Three.lean)。其余数论推导仍待独立审阅。查新只覆盖可找到的公开来源，下文逐项列出相近工作。

## 1. π 与 ζ(3) 的数字块为何出现三分之一这个指数？

**结论。** 固定整数底 $`b\ge2`$，独立选取 $`\pi,\zeta(3)`$ 的任意两个长度 $`N`$ 的数字块 $`W_1,W_2`$（起点均不超过 $`CN`$，$`C`$ 任意固定）。把块当作整数，令 $`B=b^N`$。寻找不全为零的整数 $`a_1,a_2`$ 与整数 $`k`$，使

```math
  |a_i|\le H,\qquad |a_1W_1+a_2W_2-kB|\le H.
```

同时约束系数和余差所需的最小 $`H`$ 是 **$`B^{1/3+o(1)}`$**，对起点一致。加入 $`\zeta(5)`$ 的块，指数变成 $`1/4`$。一般 $`d`$ 个与 1 有理线性无关的实曲线周期，指数 $`1/(d+1)`$。

还可以估计命中次数。在 $`d`$ 个各长 $`H`$ 的任意系数窗口里，数出组合模 $`B`$ 落进任意长 $`H`$ 余数窗口的次数。设 $`H\le B`$，在 $`H\ge B^{1/(d+1)+\delta}`$ 时次数一致渐近于 $`H^{d+1}/B`$。在 $`H\le B^{1/(d+1)-\delta}`$ 时每组窗口至多一次。这里并没有证明 $`\pi`$ 或 $`\zeta(3)`$ 的数字各自正规。

### 证明

用 [OpenAI 382 族的周期子空间定理与奇 ζ 独立性](https://github.com/openai/math/blob/main/lean/docs/382.md)。周期域的定义要求路径端点是代数点，且沿途形式正规。这在此处可以逐项落实。π 来自 $`\mathbb G_m`$ 上单位圆的 $`dz/z`$ 环路积分乘以 $`1/(2i)`$。对奇 ζ，可在去掉 $`0,1`$ 的仿射线上，从 $`-1`$ 沿左侧圆弧走到 $`\pm i`$，用 $`d\operatorname{Li}_s(z)=\operatorname{Li}_{s-1}(z)dz/z`$ 和 $`d\operatorname{Li}_1=dz/(1-z)`$。从 $`\operatorname{Li}_1(-1)=-\log2`$ 开始，迭代积分依次给出 $`\operatorname{Li}_s(\pm i)-\operatorname{Li}_s(-1)`$。级数恒等式 $`\operatorname{Li}_s(i)+\operatorname{Li}_s(-i)=2^{1-s}\operatorname{Li}_s(-1)`$ 对 $`s\ge2`$ 解出 $`\operatorname{Li}_s(-1)`$，再用 $`\operatorname{Li}_s(-1)=-(1-2^{1-s})\zeta(s)`$。不需要在极点上取端点。

令 $`S=\{p:p\mid b\}`$，$`u_S(a)=|a|\prod_{p\in S}|a|_p`$（$`u_S(0)=1`$）。对 $`x=(x_0,\ldots,x_d)`$ 记 $`L(x)=x_0+\sum_i\xi_i x_i`$。子空间定理给出，对任意 $`\varepsilon>0`$，所有非零整数向量都满足

```math
 |L(x)|\prod_{i=1}^d u_S(x_i)\ \gg_{\xi,b,\varepsilon}\ \|x\|_\infty^{-\varepsilon}.
```

下面排除例外子空间。假如常数取 1 时有无穷反例，取含无穷反例的最小维有理子空间 $`V`$。一维上沿本原整向量的倍数，$`|L|`$ 线性增长。若维度 $`m\ge2`$，选 $`m-1`$ 个非首坐标在 $`V`$ 上线性独立，再补一个坐标成基，投影 $`y`$ 仍是整数。无穷位取所选 $`m-1`$ 个坐标和 $`L`$，有限位取所有坐标。由于 $`1,\xi_i`$ 有理线性无关，$`L`$ 在补方向非零，故这些形式独立。乘积不超过原式左端（有限位多出的因子至多 1，舍掉的 $`u_S`$ 至少 1）。应用子空间定理把反例压入有限个真子空间，矛盾。最后把有限个反例吸收到常数里。

若块起点为 $`m_i`$，写 $`W_i=\lfloor B\{b^{m_i}\xi_i\}\rfloor`$。代入 $`x_i=a_i b^{m_i}`$，$`x_0=-k-\sum_i a_i\lfloor b^{m_i}\xi_i\rfloor`$，得到

```math
 |L(x)|\le(d+1)H/B,\quad \prod_i u_S(x_i)\le H^d,\quad
 \|x\|_\infty\ll_{\xi,d} H b^{\max_i m_i}.
```

因此 $`N\le\varepsilon\max_i m_i+(d+1+\varepsilon)\log_b H+O(1)`$。让 $`\varepsilon`$ 任意小就是临界下界。上界由抽屉原理给出。把 $`(H+1)^d`$ 个系数向量 $`0\le a_i\le H`$ 的余数排在周长 $`B`$ 的圆上。最近两个余数相减，在 $`H=\lfloor B^{1/(d+1)}\rfloor`$ 时给出大小至多 $`H`$ 的整数余差（允许重复余数）。

为了估计命中次数，取余数格 $`\Lambda=\{(a,t)\in\mathbb Z^{d+1}:\sum a_i W_i\equiv t\bmod B\}`$。它的行列式是 $`B`$，最短非零向量的无穷范数就是临界 $`H`$（纯 $`t`$ 向量至少 $`B`$）。Minkowski 第二定理对单位立方体给出 $`\prod_j\lambda_j\le B`$，进而最长的逐次极小值也至多 $`B^{1/(d+1)+o(1)}`$。用 $`d+1`$ 根独立短向量生成子格。每个陪集都能用直径 $`O_d(\lambda_{d+1})`$ 的半开平行体铺满空间。将目标盒分别向内、向外扩这个距离计数，再加总各陪集，给出体积除以 $`B`$ 和相对误差 $`O_d(\lambda_{d+1}/H)`$。小盒里两点之差会短于第一极小值，所以至多一点。

**编辑距离。** 即使两边先分别跳过不超过 $`N^\theta`$ 位（任意固定 $`0\le\theta<1`$），各取 $`N`$ 位，它们的插入／删除／替换距离除以 $`\log N`$ 仍趋于无穷。一个连续匹配段在上式取 $`H=1`$，因此长度至多 $`\varepsilon M+O(1)`$，$`M`$ 是当前两条读头的最大位置。一次编辑最多推进 1。一段匹配后 $`M'\le(1+\varepsilon)M+O(1)`$。从 $`N^\theta`$ 走到至少 $`N`$，需要至少 $`((1-\theta)\log N-O_\varepsilon(1))/\log(1+\varepsilon)`$ 步。$`E`$ 次编辑只有至多 $`E+1`$ 段匹配。让 $`\varepsilon`$ 任意小即可。

**先例。** [Adamczewski–Bugeaud](https://irma.math.unistra.fr/~bugeaud/travaux/ProxNbsAlg1.pdf) 已用于代数无理数的数字展开相似性，子空间定理也早已用于数字复杂度。这里查的是包含曲线周期、独立选择窗口、允许系数随块变化的**临界指数与盒计数**。

## 2. 逐个添素数，类群的罕见尖峰有多高？

**结论。** 从 $`[X,2X]`$ 均匀不放回、按顺序选 $`m`$ 个 $`1\bmod4`$ 的素数 $`p_i`$，$`m\to\infty`$，$`m\le(1-\varepsilon)\log_2 X`$。令

```math
 D_t=\prod_{i\le t}p_i,\quad K_t=\mathbb Q(\sqrt{D_t}),\quad
 R_t=\dim_{\mathbb F_2}\bigl(2\mathrm{Cl}^+(K_t)/4\mathrm{Cl}^+(K_t)\bigr).
```

这里逐步扩大判别式的素因子集合。令 $`\pi_r\propto\prod_{j=1}^r(2^j-1)^{-1}`$，$`p_k=\sum_{r\ge k}\pi_r`$。对所有 $`L<m`$，尾部 $`(R_{L+1},\ldots,R_m)`$ 的分布距 i.i.d. $`\pi`$ 序列的总变差至多

```math
 O\left(2^{m/2}X^{-1/2}\log^4X+\rho^L\right),\qquad 0<\rho<1.
```

于是最大 4-秩除以 $`\sqrt{2\log_2m}`$ 概率收敛到 1。更精细地令 $`B_m=\lfloor\sqrt{2\log_2m+1/4}\rfloor`$。最大值以 $`1-o(1)`$ 概率在 $`B_m-1,B_m`$ 两个整数，前者的概率为 $`\exp(-mp_{B_m})+o(1)`$。若 $`mp_k\to\lambda<\infty`$，超过或等于 $`k`$ 的次数收敛到 $`\mathrm{Poisson}(\lambda)`$。

### 证明

1. **素数 → 公平随机图。** 给定前 $`r`$ 个素数，下一颗的 $`r`$ 个符号 $`(p_i/p)`$ 的非平凡 Walsh 系数，是一个非主二次 Dirichlet 特征在 $`p\equiv1\bmod4`$ 上的平均。限制模 4 后用原特征及其 $`\chi_4`$ 扭曲，两者仍非主、导子至多 $`4(2X)^r`$。[OpenAI 384 族的 Dirichlet GRH](https://math.mit.edu/~drew/erh/) 加 [Grenié–Molteni 的一致素理想显式估计](https://arxiv.org/pdf/1312.4463#page=3)（亦可用 Dirichlet 显式公式）、分部求和和删去至多 $`r`$ 个旧素数，给出统一 $`O(X^{-1/2}\log^4X)`$ 界。Parseval 与 Cauchy–Schwarz 把一列的总变差压到 $`O(2^{r/2}X^{-1/2}\log^4X)`$。逐列耦合求和，得到结论中的第一个误差项。二次互反保证符号对称。
2. **公平随机图 → Rédei 矩阵。** 以勒让德符号为边，$`L_t`$ 是图在 $`\mathbb F_2`$ 上的拉普拉斯矩阵。由 [Rédei–Reichardt 公式](https://doi.org/10.4153/CJM-1994-005-2)，删最后一个顶点对应的行列后，余矩阵核维就是 $`R_t`$。行和列和为零，删除不改变秩。给定旧图，新点到旧点的公平边向量 $`w`$ 使新矩阵恰为 $`L_t+\operatorname{diag} w`$。**旧对角线会翻转，矩阵并非嵌套主子阵，不能把秩直接当马尔可夫链。**
3. **复制一步 → 尾部独立。** 对同一旧图，独立抽两次新边 $`w,w'`$。无条件 $`A=L_t+\operatorname{diag}w`$ 是均匀对称矩阵，$`D=\operatorname{diag}(w+w')`$ 独立于 $`A`$，也是均匀的。由 [Xu–Zhu 定理 1.6](https://arxiv.org/html/2608.00387v1#S1.SS3)，$`(\operatorname{corank}A,\operatorname{corank}(A+D))`$ 的联合分布距 $`\pi\otimes\pi`$ 的 $`\ell^1`$ 误差为 $`O(\eta^t)`$。若 $`f_r`$ 是给定旧图的下一步核维分布，复制给出 $`\mathbb E f_r^2=\Pr(R'=R''=r)`$。展开平方并求和，$`\sum_r\mathbb E(f_r-\pi_r)^2=O(\eta^t)`$。对 $`r\le t`$ 用 Cauchy–Schwarz，剩余只付 $`\pi`$ 的尾部，得到 $`\mathbb E\,d_{\rm TV}(f,\pi)=O(\sqrt{t+1}\eta^{t/2})`$。逐步与一份条件分布始终等于 $`\pi`$ 的新样本做最大耦合，失败概率从 $`L`$ 开始求和为 $`O(\rho^L)`$，与尾长无关。
4. **尾部独立 → 极值。** $`\pi`$ 的尾部 $`p_k\asymp2^{-k(k+1)/2}`$。所有有限阶均匀对称矩阵也有同阶的核维尾上界。对每个 $`k`$ 维子空间，落入核的概率为 $`2^{-nk+\binom{k}{2}}`$，再对至多 $`O(2^{k(n-k)})`$ 个子空间求和。因此可忽略最初 $`L=\lceil\log_2 m\rceil`$ 项对罕见事件的贡献。尾部二项分布给出 Poisson 和零次概率。在 $`B_m-1`$ 处 $`mp_k\to\infty`$，在 $`B_m+1`$ 处 $`mp_k\to0`$。在 $`B_m`$ 处 $`p_k=m^{-1+o(1)}`$，故二项零次概率与 $`\exp(-mp_k)`$ 相差 $`o(1)`$。

**先例。** 单域分布是已有结果。Xu–Zhu 的矩阵二点估计是本证明明确使用的输入。他们的算术主结论涉及两个固定扭关系的虚二次域。本结论是增长长度的实二次前缀序列。另有 [Gao 的 Legendre 谱论文](https://hexagonmath.org/pdf/2611.01322v1)，讨论一个判别式上的实矩阵谱极值。

## 3. 两种误差同时存在时，能把三方共享伪装成秩一吗？

[Lean 文件](ATG_Three.lean) 中的 `bound_and_construction` 和 `exact_scaled_threshold` 分别证明下面两条有限参数结论。代码用 $`N=d-1`$，标签从 0 到 $`N`$。同时重排三个指标，再把所有指数减去最小值，张量条目只改变排列，因此可以使用单调非降的自然数指数。对这个模板，负指数的条目最多为二分之一，非负指数给出整数，故误差严格小于 1 与误差至多二分之一等价。代码用 $`1\le\lambda\le q`$，其中 $`\lambda=1`$ 就涵盖前一种要求。Roth 定理、Behrend 构造和渐近式的推导保留为书面论证。

**结论。** 令 $`Y_{ijk}=1_{i=j=k}`$，$`0\le i,j,k<d`$。仿照 [OpenAI 的两误差模型](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)，要求 $`Y=Z+G+E`$，其中 $`Z\in2^{-b}\mathbb Z`$，$`G\in2^q\mathbb Z`$，且 $`\|E\|_\infty<1`$。在对称指数模板 $`Z_{ijk}=2^{a_i+a_j-2a_k}`$ 中，精度 $`2^{-q}`$ 与分母位数之间有两个不同的阈值。

- **一般整数指数。** 必须 $`b\ge2(d-1)q`$。对任意误差目标 $`2^{-\lambda}`$，在 $`d\to\infty`$ 且 $`q/(d^2\lambda)\to\infty`$ 时能达到 $`b=(2+o(1))dq`$，并有 $`\|E\|_\infty\le2^{-\lambda}`$（若追求相对 Frobenius 误差，取 $`\lambda-\log_2d\to\infty`$）。
- **指数强制为 $`q`$ 的倍数。** 精确阈值是 $`b=2q\,L(d)`$，$`L(d)`$ 是容纳 $`d`$ 个无非平凡三项等差整数的最短跨度。于是 $`b/(dq)\to\infty`$，但 $`\log(b/q)/\log d\to1`$。后一个指数只描述增长量级。

### 证明

$`Z`$ 是三个向量的外积，确实秩一。令第三指标与前两个指标中的一个相等，则非对角指数可取 $`\pm(a_i-a_j)`$。若正的那个指数落在 $`[0,q)`$，相应的整数 $`Z_{ijk}`$ 距最近 $`2^q`$ 的倍数至少 1，矛盾。因此任两个 $`a_i`$ 至少相差 $`q`$，而最大分母来自 $`i,j`$ 均取最小指数、$`k`$ 取最大指数，恰为两倍跨度。

令 $`a_i=Hi-\lambda i^2`$，$`H=q+2\lambda(d-1)^2`$，$`q\ge\lambda\ge1`$。若 $`i+j-2k\ne0`$，二次项最多改变 $`2\lambda(d-1)^2`$，总指数要么至少 $`q`$，要么至多 $`-q`$。若 $`i+j=2k`$ 但三指标不全等，指数是 $`-\lambda[(i-k)^2+(j-k)^2]\le-\lambda`$。所以把正的大整数条目放进 $`-G`$，负指数的小条目放进 $`-E`$，对角保留 1，得到所需分解。$`b=2(a_{d-1}-a_0)\le2(d-1)(q+2\lambda(d-1)^2)`$。[配套验算](check_notes.py) 逐项检查了 24 组参数。

若 $`a_i\in q\mathbb Z`$，唯一的坏情况恰是非对角零指数，等价于 $`a_i/q,a_j/q,a_k/q`$ 成非平凡三项等差。若没有等差，负指数对应的最大绝对误差不超过 $`2^{-q}`$，正指数直接归入整除误差。给定 $`\|E\|_\infty<1`$ 即得到所述精确阈值。当额外要求 $`\|E\|_\infty\le2^{-\lambda}`$ 且 $`\lambda\le q`$ 时阈值仍成立。Roth 定理给 $`d=o(L(d))`$，[Behrend 构造](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/) 给 $`L(d)\le d\exp(O(\sqrt{\log d}))`$。

**先例与边界。** OpenAI 原文已用 Behrend 集从三条线提取共同索引。这里用于相反方向，造出两个误差通道合谋时的秩一反例。临界常数 2 只在上述对称模板内得到，不声称是任意秩一逼近的最优常数。该构造的 $`b/q`$ 很大，原文渐近稳定结论要求 $`b/q\to0`$。

## 4. 允许多项式随搜索规模变化，平方满值还稀不稀？

这里给出一条**以 OpenAI 截断 Vojta 不等式为输入的推导**。几处几何细节说明得比前三项简略，仍需独立复核。

固定 $`d,A,\epsilon>0`$。令整数多项式 $`F`$ 的次数 $`\le d`$，系数绝对值 $`\le X^A`$，有至少两个单根。在 $`|n|\le X`$ 中，满足 $`F(n)\ne0`$ 且其每个素因子至少出现二次的 $`n`$ 至多 $`O_{d,A,\epsilon}(X^\epsilon)`$，对 $`F`$ 一致。还可以忽略一个共用素数集合 $`S`$，只要 $`\sum_{p\in S}\log p\le A\log X`$。一个单根不够。$`F(x)=x(x-1)^2`$ 在平方输入上给出约 $`\sqrt X`$ 个值。一般也不能把上界改成常数。取 $`P=(M!)^2`$、$`F(x)=x(x-P)(x-2P)`$、$`X=PM`$，则 $`n=Pj`$ 对 $`3\le j\le M`$ 全部成立。

### 至少三个单根时的高度估计

设 $`H=1+\log X`$，在分裂域选三个单根 $`\alpha,\beta,\gamma`$，归一化 $`t=(n-\alpha)/(\beta-\alpha)`$，$`\lambda=(\gamma-\alpha)/(\beta-\alpha)`$。分裂域次数 $`\le d!`$，归一化对数判别式及各根高度为 $`O_{d,A}(H)`$。可取根乘首项系数作整生成元，用有限次数的单项式整基子格估计判别式。把整除首项系数、无重因子部分的判别式、分裂域判别式的素数，以及使任一不同根之差不为单位的素数放入 $`S`$，总对数代价为 $`O_{d,A}(H)`$（用高度与乘积公式）。在 $`S`$ 外 $`t`$ 整、$`\lambda`$ 与 $`1-\lambda`$ 为单位。因为单根之间模好素数互不相撞，$`t,t-1,t-\lambda`$ 一旦有正赋值就至少为 2。

取 $`k`$ 个这样的 $`t_i`$，在 $`(\mathbb P^1)^{k+1}`$ 上用边界 $`\lambda,t_i=0,1,\infty`$ 及 $`t_i=\lambda`$。把坐标边界的交层按深到浅逐次吹起。局部坐标是旧横截坐标 $`u_j=w_1\cdots w_j`$（适当置换后），对角线的真变换为区间乘积 $`w_{r+1}\cdots w_s=1`$，端点之一固定在 $`\lambda`$ 的位置。相交的这些方程在非零变量上的对数微分独立（同侧区间嵌套，两侧分离），并与零坐标横截，因而总约化边界是正规交叉。余维 $`c`$ 的坐标交层上，$`K+D`$ 的例外系数为 $`c-1+1-(c+\#\text{所含对角线})`$。每个二坐标交理想 $`(t_i-a,\lambda-a)`$ 的阶数恰为 1（若该交层含这两个条件），否则为 0。

记弦距离的负对数为 $`\ell_v`$（用归一化权重求和），$`L_a(t)=\sum_v\min(\ell_v(t,a),\ell_v(\lambda,a))`$。上述系数给出对数典范高度

```math
 h(\lambda)+\sum_i[2h(t_i)+h(\lambda)-L_0(t_i)-L_1(t_i)-L_\infty(t_i)]+O_k(1).
```

对一项 $`t`$，好素数的截断接触代价不超过

```math
 \tfrac12[3h(t)+h(\lambda)-2L_0(t)-2L_1(t)-L_\infty(t)]+O(1).
```

理由是三组完整接触高度之和为 $`3h(t)+h(\lambda)`$。删去坏素数和无穷位时，$`t=0,1`$ 的两组至少扣 $`L_0+L_1`$，$`t=\lambda`$ 的一组至少扣 $`L_0+L_1+L_\infty-O(1)`$，由局部三角不等式。剩下的贡献因赋值至少 2 而减半。减去截断代价，每个 $`t`$ 至少留下 $`\tfrac12\max(h(t),h(\lambda))-O(1)`$，因为 $`L_\infty\le\min(h(t),h(\lambda))`$。

在 [OpenAI Vojta 预印本定理 A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) 中，元组命中坏素数按支持只付一次，合计 $`O(H)`$。判别式也只付 $`O(H)`$。吹起模型的充足高度在补集上为 $`O_k(1+h(\lambda)+\sum_i h(t_i))`$，可取足够小的高度误差系数。由此对任意固定 $`\delta>0`$，让 $`k`$ 足够大，若各 $`t_i`$ 都有 $`\max(h(t_i),h(\lambda))\ge\delta H`$，元组就只能落在一个固定真闭集里。对除有限个以外的 $`\lambda`$，在纤维上限制一个消失于该闭集的非零多项式，仍是非零多项式。它不能在边长超过其各变量次数的完整笛卡尔网格上处处为零。有限个例外纤维则直接用固定四标记的乘积模型，得到同一结论。故只有 $`O(1)`$ 个高点。其余 $`h(t)<\delta H`$，次数有界的低高度代数数计数为 $`\exp(O_d(\delta H))`$。择小 $`\delta`$ 即可。

### 两个单根与带权平方满方程

恰好两个单根构成 Galois 不变的二次因子 $`G=a x^2+b x+c`$。将其与剩余因子的结式所含素数也纳入 $`S`$。则 $`G(n)`$ 在 $`S`$ 外平方满，且 $`(2an+b)^2-4aG(n)=b^2-4ac\ne0`$。单独计入至多一个使 $`2an+b=0`$ 的整数，余下情形归结到以下统一估计。当非零 $`A,B,N,u,v`$ 皆为 $`X^{O(1)}`$，且 $`u,v`$ 在共同的 $`S`$ 外平方满，带符号方程 $`Au+Bv=N`$ 的解数为 $`X^{o(1)}`$（系数固定，估计对系数一致）。

证明时先把 $`ABN`$ 的素因子加入 $`S`$，再除去 $`g=\gcd(Au,Bv)\mid N`$，得互素 $`x+y=m=N/g`$。设 $`W`$ 是 $`S`$ 外在 $`xy`$ 中出现奇数次的素数之积。则 $`\operatorname{rad}_{S^c}(xy)^2 W\le|xy|`$。对 $`t=x/m`$ 的 $`k`$ 重网格用三标记 Vojta，若 $`W>X^\delta`$，每个坐标省下 $`(\delta/2)\log X-O(1)`$，而共用坏素数只付一次。取足够大的 $`k`$，例外闭集的网格论证给出 $`O(1)`$ 个 $`t`$。低 $`W`$ 时写 $`x=d_0r^2,y=e_0s^2`$，$`d_0,e_0`$ 是带符号的平方自由数。由于 $`x,y`$ 互素，$`g,d_0,e_0`$ 的选择至多 $`O(\tau(N)3^{\#S} X^\delta(1+\log X))=X^{\delta+o(1)}`$。对每种选择，$`d_0r+s\sqrt{-d_0e_0}`$ 的范数是 $`d_0m`$。其主理想只能是 $`(d_0m)`$ 的理想因子，数量至多 $`\tau(|d_0m|)^2`$。每个理想的生成元只差单位，两嵌入绝对值在 $`X^{\pm O(1)}`$ 之间。虚二次单位数有界，实二次基本单位绝对值统一至少黄金比例，故每个理想至多多出 $`O(\log X)`$ 种。分裂情形直接在整数中分解。让 $`\delta`$ 任意小。

**先例。** [Pasten，Journal of Number Theory](https://doi.org/10.1016/j.jnt.2013.03.001) 研究 Vojta 下多项式取连续平方满值的统一界。近期 [Erdős #943 预印本](https://hexagonmath.org/pdf/2612.01710v1) 已用 Vojta 多重网格处理无权正数和。Granville 的 [固定多项式结果](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf#page=6) 与 Plymesser 的 [近期二次计数及 GitHub 笔记](https://github.com/dannyply/math-frontier) 也直接相关。前者常数依赖多项式，后者给特定二次族的无条件幂指数界。这里的比较点是对移动系数统一计数、任意分散的输入、恰好两个单根及带权有符号版本。不认领已有的无权结论。

### 本原无重根多项式可去掉系数高度限制

对本原（系数公因子为 1）、无重根的 $`F`$，次数 $`2\le\deg F\le d`$，仍有 $`O_{d,\epsilon}(X^\epsilon)`$ 的统一界，**不限制系数**。若最大根高 $`L`$ 大于一个只依赖 $`d`$ 的足够大倍数的 $`1+\log X`$，则升级为 $`O_d(1)`$。

若 $`L=O_d(1+\log X)`$，本原多项式的系数高度为 $`O_d(1+L)`$，由 Gauss 引理和 Mahler 测度与系数高度的标准比较可见。接上前文。否则，在 $`(\mathbb P^1)^{k+1}`$ 中直接用最高的根作 $`\lambda`$，整数输入作 $`t_i`$，只取对角边界 $`t_i=\lambda`$。这些对角线已是正规交叉（在共同值为无穷处改用倒数坐标），无须吹起。对数典范高度是 $`(k-2)L-\sum_i h(t_i)+O_k(1)`$。在好素数上 $`t_i-\lambda`$ 的正赋值至少是 2，截断代价至多 $`(L+h(t_i))/2`$。共用坏素数和分裂域判别式合计 $`O_d(L+1)`$，与 $`k`$ 无关。取 Vojta 的高度误差系数为 $`1/4`$，再选足够大的固定 $`k`$，当 $`L/\log X`$ 足够大时，典范高度超过右边，迫使整个网格落在真例外集。高 $`\lambda`$ 已超过有限个坏纤维的高度，插值得 $`O_d(1)`$。平移变量，还得到**任意长度为 $`X`$ 的整数区间**上的统一界。

两项条件都不可直接扔掉。去掉本原性时，$`(\lfloor X\rfloor!)^2 x(x-1)`$ 可以让所有 $`2\le n\le X`$ 合格。保留本原性但允许重根时，令 $`f(x)=x(x-1)`$、$`M=(\lfloor X\rfloor!)^2`$，取 $`F=f(f+M)^2`$。对该范围的 $`n`$，$`f(n)\mid M`$，因此 $`F(n)`$ 平方满，且 $`F`$ 仍有两个单根。次数仍须有固定上界。

## 小样本验算与查新边界

- **数字块。** 对 $`\pi,\zeta(3)`$ 的十进制小数前 3、6、9 位，穷举最小 $`H`$ 得 7、58、551。比如 $`551\times141592653-203\times202056903=37\times10^9+494`$。将三项绝对值上限压到 550 就无解。小样本只核定义和实现，不构成渐近证明。
- **检索范围。** 针对上述具体命题分别检索了数学期刊论文、arXiv 和 Hexagon 的近期预印本，以及 GitHub 上 openai/math 的总索引、对应稿件和 Lean 定义，并用关键术语组合搜索公开 GitHub。未定位到同样的数字块临界指数＋任意窗口计数、同样的增长前缀实二次类群尾部独立定理，或同一模板的两误差分母阈值。平方满支线已找到最接近的条件性研究及近期无权和预印本，仍把移动系数和去高度限制的推广标为待复核。另见 [Nilsson 的矩阵研究](https://certxiv.org/abs/certxiv:2612.00081)，与第二篇的分母估计直接相关。
- **验证范围。** [MIT 的 384 族检查](https://math.mit.edu/~drew/erh/)覆盖本笔记使用的 Dirichlet GRH。曲线周期 [整数子空间定理的证明声明](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L197) 与 [奇 ζ 独立性](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L12-L16) 取自发布库。不能用 [MIT 那九个 Schanuel 检查](https://math.mit.edu/~drew/schanuel/)替这两项背书。Vojta 支线依赖原稿定理 A，独立检查的具体范围见 [MIT 页面](https://math.mit.edu/~drew/vojta/)。这些检查不覆盖本笔记的新推导。
