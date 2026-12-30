# Q484 · refs25 torsion interfaces mapping

- 需要冻结的精确声明：对象类型、全部量词、参数范围、等号或唯一性条件、外引假设及输出类型。当前不能从名称推断“25”对应的文献定理。

- 额外假设：不得默认补入。现阶段应显式列为未核的外部黑箱。若调用依赖`SilvermanGeometric`、扭点纤维计数、`MilneFiniteFlat`、`BostDimension`、`ActionCDLower`、`milneGoodModel`或normalization/étale，这些依赖要分别登记，不能并入Refs25单项。

## TorsionGlobal

- 现有内部线索：`fwGlobalDimension`处理Field间基变换`f:X→Spec K`、`s:Spec L→Spec K`下Krull维不增。`fw_baseDim`对`A`为AbelianVariety K、`Z`为incidencePower上的闭集且`dim Z≤d`给出`dim(fwClosed A s k Z)≤d`。依赖`fwFiniteType`、`closedImmersionDimension`及affine-cover相关引理。

- 参数映射：预计由`HeightJointField`或`geometricArgsFromSilverman`传入`K,L,A,s,d,k,W,a`，其中`W`闭且不可约、`dim W=a`。这些映射仅为审计线索，必须以冻结源码的实际调用点和参数顺序为准。

## TorsionClosed

- 当前审计仅能确认其被用作扭点闭性/闭集接口的名称线索。拓扑未确定，必须区分Krull、profinite、adelic或论文指定拓扑，明确子集与闭包算子。

- 额外假设：闭性不能替代有限性。若下游使用基数有限、统一上界或合并构造，必须另有紧致性、离散性或纤维有限性引理，并显式传递基域、维数、扩张次数、几何CM排除、极化、导子和高度条件。不能把`IsClosed`或闭包等式直接当成扭点有限性。

2. 回填原始出处、页码/定理号、版本和适用条件。

3. 逐调用点记录实参映射、共同见证及直接下游。
