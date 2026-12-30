# Q484 · HeightJointField paper mapping audit

## 实际Lean定理

`Q484.AddChange.heightJointField`的声明为：给定基域`K`及数域`F,G`，以及嵌入

`σ : F →ₐ[K] AlgebraicClosure K`和`τ : G →ₐ[K] AlgebraicClosure K`，存在共同数域

`T = σ.fieldRange ⊔ τ.fieldRange`，以及`K`-代数嵌入`f,g`，满足

`∀ x y, σ x = τ y → f x = g y`。

它证明共同复合域与兼容映射的存在性。`affineHeight_common_field`利用该结论和

`HeightExtension.abscissaBaseChange`证明同一坐标族在共同域中的仿射高度相等。

## 不能由该定理推出的内容

该声明不包含N17高度主命题中的椭圆曲线`E/Q`、点族`P_i`、椭圆对数`q_i`、

Bernardi高度矩阵`H_ij`、独立性、fine regulator非退化、good ordinary reduction、

ℓ进monodromy等于Mumford–Tate、统一常数、阈值、端点或高度归一化。

它也不携带`[L:K]`归一化、绝对值族、局部高度、product formula或共同分母见证。

## 下游边界

`HeightSilvermanGeometric.lean`导入本模块，并在`SilvermanGeometric.symmetric`内部调用

`affineHeight_common_field`。该定理的输入仍是已经给定的`SilvermanGeometric A`。

它不由`heightJointField`构造`SilvermanGeometric`的存在性。

`GSilverman.geometricArgsFromSilverman`把调用者提供的

`symmetric : ∀ A, SilvermanGeometric A`转换为`(symmetric A).symmetric`，再传给

`geometricArgs`。`geometricArgs`还要求periods、finiteFlat、dimension、torsion、

division、model和normalization等显式前提。故这些内容属于外部前提或独立证明义务。

## N17映射状态

N17Lift、N17Matrix、N17Join）不能以HeightJointField的通过替代。HeightJointField最多

作为坐标域接合与共同嵌入的辅助前驱。N17的统一常数、共同分母、正规化、扭点分支、矩阵

公式及ChosenOrbitDataAt接合必须分别核验。
