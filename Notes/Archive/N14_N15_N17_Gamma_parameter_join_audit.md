# Q484 · N14 N15 N17 Gamma parameter join audit

1. **冻结参数签名并逐项对齐。** 为N14、N15、N17分别列出完整目标类型，固定曲线、基域、约化素数、点族、矩阵基底、Gamma参数、外引定理版本和共同见证。禁止用同名参数隐式替换不同对象，禁止把N14的单曲线参数提升为N15 GeometricAssembly的双曲线参数。

4. **外引条件沿依赖闭包传递。** HeightJointField必须保留good ordinary reduction及`ℓ`进monodromy=Mumford–Tate条件，并准确绑定Fan–Wan Theorem B/Proposition 18.1的版本。GeometricAssembly必须同时保留非同源、identified good reductions、至少一条无CM和固定矩阵基底。任何下游N17调用不得删除或放宽这些前提。

5. **共同见证与单曲线见证分离。** HeightJointField的`(E,P_i,q_i,H)`见证只能服务单曲线联合独立性与fine regulator接口。GeometricAssembly必须使用有序曲线对`(E₁,E₂)`、`p`、约化识别、非同源证书、无CM见证和比较矩阵基底。N17若调用两者，必须分别保存两套见证字段，并在接合处给出桥接定理。
