# Q484 · batch50 section4

- **声明** `Q484.Criterion.TraceData`结构，以及`Q484.Criterion.TraceData.exclude`定理。

- 结构参数固定为`fp : K`、`W : Submodule ℂ E`、`Φ : E →L[ℂ] ℂ`、`d f : I → ℂ`、`Z : I → E`、`a : I`、`radius : ℝ`。

- 结构内必须提供有限域扩张数据`F,J,A`及`Field F`、`NumberField F`、`Fintype J`实例，索引数据`Y,rounded,X,j`和`Y j = 1`。

- 必须提供正整数`q`、理想到子环的映射`R`、分式表示`frac`、局部同余条件`congruent`，以及误差界`err`。

- 必须冻结成本/长度/尺度数据`s,cost,u,len,C,H,γ,ε,scale,data,ideal,δ`，并核对`hstep,hu,hlen,hγ,hdim,hgap,hideal,hslack`八组不等式。

- 必须冻结`t,z,B₁,B₂,overhead,r,tol,m,Dhalf`及`ht,hr,he,hm,hD,hq'`，并核对`interp,atg,size,small,budget`五个核心接口条件。

- **真实前驱** `Q484.Criterion.Exclusion`中的`exclusion`定理及其所需的局部同余、插值、ATG和预算不等式。

## 2. OrbitFiber

- **声明** `Q484.Upper.OrbitFiber`为`Prop`定义。

- 参数及类型类须保持`K,Ξ,X`、`Field K`、`Fintype X`、`DecidableEq X`，以及`m₂,k₁,s`、矩阵族`Z`、环同态`ψ`、编码`encode`、有限类型`Y,A,I`和参数`U,r₁,x,bound,B₁,b₁,α`。

- 对每个满足`boundedLetter m₂ l`的编码字母，必须存在`U₀,M,cost,rankCost,err,fee`，并满足矩阵分解`(Z j).map ψ = U₀ j + L + E`、秩界、元素界、误差界、成本费率界。

- 必须提供左右逆矩阵`i,p`，满足`p*i=1`、元素界，以及任意词`w`上的秩缺陷不等式。

- 必须核对`n = k₁ * (3 * 2^k₁)`、`n*(err+fee) ≤ 2^(U^2)`和最终尺度不等式，保持自然数到实数的强制转换方向不变。

- **真实前驱** `Q484.Upper.AssembleFibers`及其`boundedLetter`、`waveIndices`、`repeatedBlock`矩阵接口。

## 3. MixedLogarithm

- **声明** `Q484.ReceivingFull.mixed_logarithms`，结论为`allPlacesMixedLogarithm ∧ allPlacesMixedAbelianLogarithm`。

- 输入必须完整提供`MixedArithmeticReferences`、`productKummerLower`、`LGKTheoremOne`、`fixedTerminalFlux ordinaryTargets`、存在普通探针成本的`seed`。

- 对任意数域上的阿贝尔簇提供`SymmetricHeight`，对代数闭特征零域上的阿贝尔簇提供`BostDimension`，并提供跨数域/代数闭域的`powerTorsionSource`。

- 还必须提供`corpetModel`、复球近似`complexBallApproximation`，以及图表满截面`ChartFull.characterSection84`，其中嵌入、索引和截面类型必须与源码中的`emb`, `i`, `q`完全匹配。

- **真实前驱** `all_places_mixed_logarithm`、`mixedAbelianLogarithm_of_universal`及相关`MixedArithmeticReferences`接口。
