# Q484 · torsion global closed crosswalk 20261227

- `Q484_Heights_Frobenius.tex:4443-4449` 的 `Corollary \label{saturation}` 是最接近TorsionClosed候选的纸面义务。对象为几何简单阿贝尔簇A，`rank_Z A(k)<g`，结论比较局部对数张成集合与`{Y | [b]Y∈A(k)}`。证明末句明确使用“Σ contains the torsion and is closed under division”。

- `...tex:4454-4461` 的`saturation-counterexample`给出四维Q-简单例子，说明饱和等式可失败。任何TorsionClosed接合必须保留该反例分支，不能把饱和等式推广为无条件结论。

- `...tex:4394-4441` 的主定理证明给出`Y`模torsion的分解、`saturation-test`(4400-4403)及` saturaion-pair`(4428-4429)。这些是division-hull/closure语义的前驱。

## Lean现有映射

- 假设`[NumberField K]`，`e ≫ projection I K = A.variety.hom`，sections兼容条件`hs`,`hz`。

- 结论存在`B : FinitePlace K → ℝ`，`1 ≤ B v`且cofinite处`B v=1`，并对任意有限处v、指数t>0、完备超度量代数F、满足`‖algebraMap K F z‖=(v z)^t`的规范化，以及`Y`、chart、n`，若`n • Y=0`，则`‖n • chartVector ...‖ ≤ (B v)^t`。

- 证明直接调用`standard_vector_power`与`chart_torsion`。它是局部扭点坐标界，不是全局扭点有限性或闭包定理。

- 原稿`saturation`证明依赖几何简单性、Mordell–Weil秩条件、division closure以及文中引用的Chow定理/刚性等外部事实。Lean现有`finiteTorsion`只显式使用`standard_vector_power`、`chart_torsion`等项目内部接口，未核对这些外引是否覆盖`saturation`的全部量词。

当前可确认的链条是：`chart_unit_torsion`/`chart_padic_torsion` → `finiteTorsion` → `torsion_bounds`，以及独立抽象链`torsion_detected_at_level` → `completed_torsion_injective`。它们尚未接回原稿Corollary `saturation`或任何名为TorsionGlobal/TorsionClosed的全局声明。状态应记为“纸面候选，待核”，不计正式覆盖。
