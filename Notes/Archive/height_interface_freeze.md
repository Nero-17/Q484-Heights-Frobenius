# Q484 · height interface freeze

## 1. HeightJointField（N17）

**拟冻结量词与对象**

先固定数域`K`、有限扩张`L/K`、论文规定的参数数据及其全部假设，再对每个允许的点或点组`x`给出联合高度界。接口必须显式携带`[L:K]`、绝对值族及归一化。建议骨架为

`∀ K [NumberField K], ∀ L [FiniteExtension L K], ∀ p [paper hypotheses], ∃ C(K,L,p), ∀ x [admissible], HeightJointField K L p x ≤ C * E(K,L,p,x)`。

这只是接口骨架。若原定理先固定常数或使用不同量词顺序，必须按原文改回。`h`、`hat h`、局部高度和场扩张修正项必须分型，不得隐式转换。

**共同见证**

一个常数、有限例外集、共同分母或阈值必须同时覆盖所有点、嵌入和迭代步。复合扩张`K ⊂ L ⊂ M`时保留塔式归一化，`[L:K]=1`时回到基础域结论。

**未决核验**

完整Lean签名、N17逐字量词、常数依赖和Frobenius良好约化条件尚未从canonical源码与原文回填。当前仅可标记“纸面冻结待回填”。

## 2. HeightSilvermanGeometric

固定数域`K`、定义在`K`上的光滑射影阿贝尔簇`A`、维数、对称充足极化或等价闭嵌入，以及统一二次高度`h`。接口需说明任意代数闭包点`z`、点所在数域扩张`F/K`、`[F:ℚ]`归一化、嵌入`σ`、齐次坐标`x`和局部开集条件，并给出与几何或canonical高度的比较常数`C`。现有记录中的候选结论是存在射影嵌入、统一二次高度和与点无关的`C`，使归一化坐标高度与`h(z)`相差至多`C`。

**外引条件**

Silverman型存在性、极化对称性、模型与地方项、扩张域归一化、代数闭包中的点以及高度零点与扭点的适用条件均须登记为外部黑箱。`SilvermanGeometric.symmetric`可作为内部转换候选，但不能把外引存在性标为论文自身已证。

`SilvermanGeometric.symmetric → geometricArgsFromSilverman(symmetric) → geometricArgs → GeometricSources → geometricIntroductionJoin25`。所有下游必须逐项映射基域、极化、点扩张和常数。

## 3. TorsionGlobal与TorsionClosed

**TorsionGlobal拟冻结声明**

固定论文对象（阿贝尔簇或指定方案）、基域`K`、扩张`L`、维数、局部有限型态射和所有几何排除条件。分别区分“每个对象存在界”和“在固定维数、基域次数、导长等参数下存在统一界”。扭点有限性必须写清是群有限、固定次数扭点集合有限，还是每个扩张纤维有限。

**TorsionClosed拟冻结声明**

固定阿贝尔簇、扩张、闭子概形或闭集、拓扑、有限性输入、维数上界和纤维构造。若结论使用闭性，必须明确拓扑及闭包算子。`IsClosed`不能直接推出有限基数，除非另有紧致性或离散性引理。

## 4. JUHeightDehom及高度转换

固定带归一化绝对值族的基域`K`，射影点`P=[v₀:…:vₙ]`，chart索引`i`及非零证明`vᵢ ≠ 0`。仿射坐标为`aⱼ=vⱼ/vᵢ`。候选双向比较为`h_aff(a) ≤ h_proj(P)+Cₙ`和`h_proj(P) ≤ h_aff(a)+Cₙ`，但加法/乘法高度、权重、product formula和常数必须由canonical定义确定。证明需保留代表元缩放不变性、每个place的局部估计及product formula消去缩放项。
