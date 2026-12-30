# Q484 · milne external interface audit 2026-12-27

Milne链由`Q484.HeightFull.h23Milne`接收5项显式前提后导出`RankMilneRealUniformization`。当前源码没有把这些前提封装成无参定理，因此不能把该链标记为已完成的外引接合。

- `regular : ∀ W [W.IsElliptic], RankMilneRegularCurve W (Regular W.toAffine)`

- `scalar : RankMilneScalarSource Regular`

- `unique : RankMilneLatticeUnique`

最终目标的量词是任意域`K`（`Field`、`CharZero`、`IsAlgClosed`）、嵌入`τ : K →+* ℂ`、自同构`σ`满足共轭条件、椭圆Weierstrass曲线`E`、自同态`c`及其单射和坐标共轭条件，随后对任意`f`与多项式`P,Q`，在`onGraph`最终余有限条件下给出统一化参数`π,Λ,a`。

`RankMilnePeriodSource`仅定义为`entry75LatticeExistence ∧ entry75ShortUniformization`，其出处与适用条件需在Entry75外引审计中单列。
