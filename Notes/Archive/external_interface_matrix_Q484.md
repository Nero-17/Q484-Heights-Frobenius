# Q484 · external interface matrix Q484

## Q484外引接口矩阵

模块/接口 · 出处或黑箱 · 适用条件 · Lean接口 · 论文自身接合义务

Katz/Entry76TraceExternal · 有限迹、行列式与比较矩阵黑箱 · `p=11`专例，特殊纤维满足迹/行列式公式并存在Frobenius相似变换 · `Entry76TraceData.finiteTrace`, `.finiteDet`, `.compare` · 构造输入、证明每条特殊纤维条件、核对比较矩阵与唯一零点

ChartFull/External · Fan–Wan p.84(19.3)限制版 · 嵌入、基点、指数核、增长条件 · `externalFW : characterSection84 ...` · 把Q484对象映射到原文参数，证明嵌入、基点、核和增长假设，保留页码及版本 · 待核，只有源码注释和接口名

Refs25.GeometricAssembly · `fw_components`, `GeometricSources.toSources` · 需核对`assemble`、`fw_baseDim`、`fw_components`全部量词及外部假设 · `Refs25.GeometricAssembly.GeometricSources.toSources (r : GeometricSources) : Sources` · 完成`ShiftedAtoms`桥接、`hmarked`、`M=Ms`、`g*s=1`或等价吸收式，核对`ix/π/curveBoxMarkedPoint`坐标对应

JMapHeightN17Torsion · 模块自身及其登记外引 · `JMapHeightN17Torsion.lean`

TorsionGlobal/TorsionClosed · 扭点/有限生成与几何约化外引 · 素因子范围、统一常数、闭包与有限性映射条件 · 目标声明及其直接导出 · 核对量词、域、常数和闭包映射，登记全部外引来源和参数代入
