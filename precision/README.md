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
lake env leanchecker -v ATG_OddModulus ATG_Tensor ATG_MixedBase BoundedRank PlaceBounds HeightGap SmallDenominators RatioBounds NearMinimum Tables Precision
```

最后一条命令让 Lean 内核重新检查列出的 11 个模块。`#print axioms` 会列出主要结论使用的公理。八个结论都只依赖 `propext`、`Classical.choice`、`Quot.sound`。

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

`GreatWave.SmallDenominators.Fits k a c` 记录 $`x=3^a/2^k`$ 和 $`y=3^c/2^k`$ 的大小与三条余数条件。从三人问题到这个整数模型的化简见[题解](../precision.md)。上表的形式化范围不包括 Python 枚举的最小值、[精度档的长期比例](limits.md#能省的精度档占多少)和[三条书面估计](estimates.md)。
