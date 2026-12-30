# 外部结果与适用条件核对线索

- **HeightFull/RankExternalJoint** `rankAdditionSource`, `rankLongSource`, `rankSigmaSource`, `lattice`, `P/free`; `rankAnalyticLift`, `rankStandardParam`, `rankLongPrimitive`。适用条件为Weierstrass判别式非零、素数实例、点集线性独立、周期/对数/σ数据。对应接口为`HeightFull/RankExternalJoint.lean`中的外引声明及其参数。
- **Katz/Entry76External** Mohajer 10.6等，`entry76Windows`, `Mohajer71`, `entry76Geometry`, `sb83`, `sb810`, `sb86`。适用条件为`p≥5`、椭圆性、普通性、整数映射满射、几何同源、排除0与1728。对应接口为`Katz/Entry76External.lean`。
- **Katz/Entry76TraceExternal** 有限迹、行列式与比较矩阵黑箱。适用条件为`p=11`专例，特殊纤维满足迹/行列式公式并存在Frobenius相似变换。对应接口为`Entry76TraceData.finiteTrace`, `.finiteDet`, `.compare`。
- **ChartFull/External** Fan–Wan p.84(19.3)限制版。适用条件为嵌入、基点、指数核、增长条件。对应接口为`externalFW : characterSection84 ...`。
- **Spectral/ATG** ATG5.8。适用条件为placement、diameter、half-perimeter，非负性及二进制/整数性。对应接口为`Spectral/ATG.lean`局部接口。
- **Perimeter/FlatLaw** ATG7.1及FlatLaw。适用条件为固定terminal flux、二进制分母、Kirszbraun extension、ordinary seed。对应接口为`Perimeter/FlatLaw.lean`、`Tensor/ProbeFlatModel.lean`。
- **Spectral/TargetAxioms** `NormalizedProbeLimit`, `ordinary`。适用条件为每个目标项ordinary且归一化探针极限存在。对应接口为`Spectral/TargetAxioms.lean`。
- **Perimeter/External** `ExternalFlatPrice`, `ExternalDiagonalCopy`。适用条件为调用者须先提供对应Prop证明。对应接口为`Perimeter/External.lean`。
- **Refs25.GeometricAssembly** `fw_components`, `GeometricSources.toSources`。适用条件为需核对`assemble`、`fw_baseDim`、`fw_components`全部量词及外部假设。对应接口为`Refs25.GeometricAssembly.GeometricSources.toSources (r : GeometricSources) : Sources`。
- **JMapHeightN17Torsion** 模块自身及其登记外引。适用条件为冻结源码、同批`.olean`、声明和下游版本一致。对应接口为`JMapHeightN17Torsion.lean`。
- **TorsionGlobal/TorsionClosed** 扭点/有限生成与几何约化外引。适用条件为素因子范围、统一常数、闭包与有限性映射条件。对应接口为目标声明及其直接导出。
