# Q484 · batch50 section3

1. 固定两条椭圆曲线`E_1,E_2`及共同约化素数`p`，给出两条曲线到约化对象的明确识别。

2. 证明`E_1,E_2`满足非同源条件，并保留该证书作为后续晶体比较的共同输入。

3. 指定至少一条曲线无CM，记录无CM见证及其适用范围。

4. 冻结两条曲线的good-reduction条件，不能把“identified good reductions”扩大为任意约化。

5. 冻结晶体比较矩阵的有序基底、矩阵方向和归一化，证明其超越次数目标为3。

7. 维持与Universal vector extension logarithm genericity及Waldschmidt rank corollary框架的依赖边界。Section 3不得把这些外引结果改写为无条件自含结论。

对应义务 · 冻结输入与共享见证

N3-01 · 两曲线、共同素数和identified good reductions的对象声明 · `E_1,E_2,p`，两条约化识别，good-reduction条件

N3-02 · 非同源条件及证书 · 有序曲线对`(E_1,E_2)`、非同源证书

N3-03 · 至少一条无CM及见证 · 无CM曲线标识、无CM证明接口

N3-04 · 晶体比较矩阵与固定基底 · 矩阵基底、比较矩阵、归一化、约化识别

N3-05 · 超越次数为3的主结论 · N3-01…N3-04全部共享见证，外引条件完整

N3-06 · 非标量endomorphism的trace/determinant描述 · 同一`E_1,E_2,p`、矩阵基底、非同源和无CM见证

## 共享见证与不可混用项

- GeometricAssembly使用有序曲线对`(E_1,E_2)`、共同素数`p`、两条identified good reductions、非同源证书、至少一条无CM见证、矩阵基底及晶体比较矩阵。

- HeightJointField使用单曲线`E/Q`、独立有理点`P_i`、椭圆对数`q_i`、Bernardi高度矩阵`H_{ij}`、good ordinary reduction和`ℓ`进monodromy=Mumford–Tate条件。

- `P_i,q_i,H_{ij}`不能充当第二条曲线、双曲线矩阵基底或GeometricAssembly的非同源证书。单曲线结果不能直接推出双曲线Frobenius接合。
