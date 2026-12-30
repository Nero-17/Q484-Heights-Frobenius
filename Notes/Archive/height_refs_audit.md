# Q484 · height refs audit

## SilvermanGeometric

- 对象：K为Field且NumberField，A为AbelianVariety K。

- 声明：存在射影嵌入e、统一二次高度h与点无关常数C。对任意代数闭包点z，存在坐标b、局部开集条件、任意数域F、K-代数嵌入σ及齐次坐标x，满足归一化坐标比与\(|h_{aff}(x)/[F:Q]-h(z)|\le C\)。

- 结论：`SilvermanGeometric.symmetric`推出`SymmetricHeight A`。

- 下游：`geometricArgsFromSilverman`的`symmetric`输入，随后进入`geometricArgs`与`geometricIntroductionJoin25`。

- 状态：转换引理已在源码中给出。`SilvermanGeometric`存在性仍是外部前提，需核对原论文定义与坐标归一化条件。

## TorsionGlobal / TorsionClosed

- `fwGlobalDimension`：K,L为Field，X为Scheme，f:X→Spec K局部有限型，s:Spec L→Spec K。结论为基变换后的Krull维不增。证明依赖affine cover、openEmbeddingDimension、fwAffineDimension。

- `fw_baseDim`：K,L为Field，A为AbelianVariety K，Z为incidencePower上的闭集，dim Z≤d。结论`dim(fwClosed A s k Z)≤d`。依赖`fwFiniteType`、`fwGlobalDimension`、`closedImmersionDimension`。

- 状态：两项是内部维数传递证明。`TorsionDimension`、`OpenDimension`等被引维数引理仍需作为外引依赖审计。

## Fan–Wan torsion estimate

- `powerTorsionSource_of_FW_cosets`输入K为Field+NumberField，L为Field+CharZero+IsAlgClosed。外部估计对任意A,s,d,k及闭非空Z、dim Z≤d，给出C使所有N>0与coset代表b的N-幂纤维有限，基数≤C·N^(2d)。

- 缺口：原文版本、页码、符号及覆盖Q484全部闭不可约分支需逐项核对。

## geometricArgsFromSilverman

- 显式前提共8类：periods、MilneFiniteFlat、BostDimension、torsion纤维计数、SilvermanGeometric、ActionCDLower、milneGoodModel、normalization/etale。

- torsion参数量词：K[Field][NumberField]，L[Field][CharZero][IsAlgClosed]，A、s、k、W、a，W闭、不可约、dim=a，给出统一C与所有N>0、b的有限纤维计数界。

- 状态：仅`symmetric`由`SilvermanGeometric.symmetric`内部转换，其余均为显式黑箱。不得将`geometricArgsFromSilverman`标为无外部假设完成。
