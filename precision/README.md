# 分母指数的证明与复算

[题目与解答](../precision.md) · [放宽分母上限](limits.md) · [三条书面估计](estimates.md) · [仓库首页](../README.md)

## 复算前 12 档精度

在仓库根目录用 Python 3.10 或更高版本执行

```sh
python check_precision.py
```

[程序](../check_precision.py)只使用标准库，无需安装 Lean。输出中的 `b2`、`b3` 是两人、三人各选 0 或 1 时的最小公共分母指数。每个指数对 $`(i,j)`$ 表示比值 $`2^i3^j`$。`vector` 给出两人解的较大比值，`first` 和 `second` 给出第一种三人最优解的 $`x,y`$。`classes` 是忽略符号、人员顺序和同时对调号码后的三人最优解种数。最后一列要求 $`x,y`$ 的约分分母都等于 $`2^k`$。

程序使用整数枚举，并用精确分数检查每种三人最优解的八个条目。全部 12 档都会另用逐位除法从两个方向枚举比值，核对最小值和最优解的完整清单。最后一列从第 2 档起使用已证明的公式，并以模幂验证构造。程序还会列出第 2 至 100 档中，允许两个分母达到原来四倍后，最优指数下降的所有档位。

## 检查任意精度的定理

请保留完整仓库。本目录沿用上级目录中的三份源码，使用独立的 [Lean 4.37.0-rc2](lean-toolchain) 项目。[依赖清单](lake-manifest.json)指定了 [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/b8a530d2d3fb062f4c05a3e895534b31f477cb63) 和 mathlib 等库的具体版本。首次构建需联网下载依赖和数学库的预编译文件。

安装 [elan](https://github.com/leanprover/elan) 后，从仓库根目录执行

```sh
cd precision
lake exe cache get
lake build
lake env leanchecker -v ATG_OddModulus ATG_Tensor ATG_MixedBase BoundedRank PlaceBounds HeightGap SmallDenominators RatioBounds NearMinimum Tables Precision Lattice Movement ShortSteps Bridge Profile SharpFamily DensePowers Terminal Rounding Lifetime Primitive SharpLoss Avoidance Powers SquareSearch SquareCases SquareWitness Square2027 SquareLift
```

最后一条命令让 Lean 内核重新检查列出的 30 个模块。`#print axioms` 会列出主要结论使用的公理。本目录列出的 48 项检查都只依赖 `propext`、`Classical.choice`、`Quot.sound`。

### 定理与源码

| 文件 | 检查的内容 |
| --- | --- |
| [BoundedRank.lean](BoundedRank.lean) | `Within` 定义给定分母指数预算下的可行性。`two_linear`、`one_linear` 构造上界，`extract_large` 从一项表示中提取整数逼近问题 |
| [PlaceBounds.lean](PlaceBounds.lean) | 处理整数的素因子和绝对值。`line_gap` 证明有限条直线上非零相对误差存在统一正下界 |
| [HeightGap.lean](HeightGap.lean) | 选取子空间定理所需的线性式，估计坐标大小和各处绝对值的乘积 |
| [Precision.lean](Precision.lean) | `integer_gap` 解决整数逼近问题，`superlinear` 排除任何固定线性预算，`linear_budget_iff` 给出所有底数和模数的分类，`six_seven` 处理底数 6、模数 7 |
| [SmallDenominators.lean](SmallDenominators.lean) | 在两个约分分母都等于 $`2^k`$ 的整数模型中，`forced_multiple` 证明指数和的整除限制，`sharp` 证明最小值为 $`3\cdot4^{k-1}`$，其中 $`k\ge2`$ |
| [RatioBounds.lean](RatioBounds.lean) | `Works` 用两个既约分数描述三人问题。`no_mixed` 排除混用分母素因子的情况，`order_bound` 从三个误差条件推出乘法阶限制 |
| [NearMinimum.lean](NearMinimum.lean) | `sharp` 证明两个分母上限可在 $`2^k`$ 到 $`4\cdot2^k`$ 之间独立选择时的精确公式 |
| [Tables.lean](Tables.lean) | `Works.within` 把一对可行分数放回三张表，检查八个条目。`three_upper` 给出自由选择分母时的三人上界 |

在 `ATG.Tensor.Within n d C M k b r` 中，人数是 $`n+1`$，每人可选 $`d`$ 个号码，模数为 $`M`$，误差上限为 $`2^{-k}`$。公共分母 $`D`$ 为正且整除 $`C^b`$。分子表由 $`r`$ 个有理外积相加得到。除以 $`D`$ 可以并入每项中同一位参与者的数值表，因此与题目中的表示等价。

`GreatWave.SmallDenominators.Fits k a c` 记录 $`x=3^a/2^k`$ 和 $`y=3^c/2^k`$ 的大小与三条余数条件。从三人问题到这个整数模型的化简见[题解](../precision.md)。以上形式化范围不包括 Python 枚举的最小值、[精度档的长期比例](limits.md#能省的精度档占多少)和[三条书面估计](estimates.md)。

### 模数 7 的增长问题

[三人问题的后续研究](../growth.md)把同一族的表放在一起研究。下表列出了相关形式化结果。

| 文件 | 检查的内容 |
| --- | --- |
| [Lattice.lean](Lattice.lean) | `triangle_iff` 把原题化为三个合格格点，`scan_iff` 给出枚举所用的整数条件。`rigid_multiples` 和 `halve_pair` 处理小幅移动和两个比值同时减半 |
| [Movement.lean](Movement.lean) | `jump_before` 和 `infinitely_many_jumps` 证明逐档任取一个合格点时，指数必定无穷多次大幅改变 |
| [ShortSteps.lean](ShortSteps.lean) | `short_steps` 逐一证明中间乘数、分母整除和大小条件 |
| [Bridge.lean](Bridge.lean) | `interpolate` 构造中间精度的三个比值，`budget_step` 把它们变回原始的三张表 |
| [Profile.lean](Profile.lean) | `Profile.Has.step` 证明同一族若能多做到两位，增加一位时所需预算至多增加 3 |
| [SharpFamily.lean](SharpFamily.lean) | `family_exact` 证明指定解族的三档最低预算恰为 143、146、147，第四档起无解 |
| [DensePowers.lean](DensePowers.lean) | `dense_powers` 在正有理数开区间中找出幂比，两个指数可同时任意大 |
| [Terminal.lean](Terminal.lean) | `any_last_jump` 证明指定档位和非负整数涨幅后，存在恰好在该处达到末档且涨幅符合要求的解族 |
| [Rounding.lean](Rounding.lean) | `round_free` 和 `round_constrained` 把两个有理数乘数换成只含素因子 2 和 3 的正整数 |
| [Lifetime.lean](Lifetime.lean) | `Basis.necessary`、`Basis.recover` 和 `Basis.sufficient` 证明放宽后的精度判据、恢复整数解的三个界和至多损失一位的推论 |
| [Primitive.lean](Primitive.lean) | `normalized_iff` 把原题与标准化后的解族联系起来。`estimate_of_within`、`within_of_estimate` 证明只用第一档的解估计后续预算的两个方向 |
| [SharpLoss.lean](SharpLoss.lean) | `miss_free`、`miss_even`、`miss_odd` 证明恢复整数限制时的三个倍数均不可减小 |
| [Avoidance.lean](Avoidance.lean) | `Process.avoidance` 证明[高预算档位分析](../growth/peaks.md)中第 3.1 节用到的有限概率不等式。样本、上界和权重都可以用有限前缀和有理数表示 |
| [Powers.lean](Powers.lean) | `reachable_iff` 判定允许改变指数时能达到哪些余数，`prescribe` 和 `prescribe_errors` 证明有限多个幂的区间和有符号档位都可以单独指定 |
| [SquareSearch.lean](SquareSearch.lean)、[SquareCases.lean](SquareCases.lean) | `unique_root` 和 `sound` 证明从平方余差恢复原数余数的唯一性和枚举的充分性。`checked_two` 与 `checked_three` 由内核算完所有需要检查的分母 |
| [SquareWitness.lean](SquareWitness.lean)、[Square2027.lean](Square2027.lean) | 验证五个具体例子，并由 `all_residues`、`minimum`、`exact_minimum` 证明平方问题的完整余差清单和两个最小分母 |
| [SquareLift.lean](SquareLift.lean) | `pair_two`、`pair_three` 证明原数和平方的两个同余式有公共分子指数的充要条件。指数的下限可任意指定 |

[前 30 档的整数穷举与数据](../growth/README.md)单独复算。Lean 检查了判断格点是否合格所用的算术等价关系。这 30 档的最小值由计算检验。[第 8 档与第 2027 档的平方问题](../growth/square.md)包括有限枚举在内都经过了 Lean 内核检查。[一般档位的最小分母公式](../growth/formula.md)使用书面证明和程序检验。关于实数模数的增长率、尾部概率与例外集合维数，除了上表说明的概率不等式，使用书面证明。
