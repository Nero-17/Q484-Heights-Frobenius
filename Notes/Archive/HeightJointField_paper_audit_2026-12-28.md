# Q484 · HeightJointField paper audit 2026-12-28

## 精确对象与结论

- 对象为椭圆曲线`E/Q`及线性独立有理点`P_1,...,P_r`。

- `q_i`表示对应椭圆对数，`H_{ij}`表示Bernardi高度配对矩阵，采用SW第1769–1770页归一化。

- 目标是证明`q_i`与`H_{ij}`（`i≤j`）在代数意义下联合独立。

- 直接推论是`H`限制到`ker(q^t)`非退化，供fine regulator非零及后续signed regulator结论使用。

依赖Fan–Wan Theorem B/Proposition 18.1。适用条件包括处处good ordinary reduction及ℓ进monodromy等于Mumford–Tate。good reduction条件只能按声明的素数和约化条件使用，不能扩大为任意约化。

HeightJointField见证包括`E`、`(P_i)`、`(q_i)`、`H`及其归一化/基底、约化数据和Fan–Wan版本。GeometricAssembly另需有序曲线对`(E_1,E_2)`、非同源证书、共同约化素数`p`、identified good reductions、至少一条无CM、比较矩阵及固定基底。单曲线见证不得填入双曲线接合字段。
