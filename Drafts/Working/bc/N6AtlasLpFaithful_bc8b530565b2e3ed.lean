import JMapBridgeN6LpEnergyRepresentative
import Mathlib.MeasureTheory.Measure.OpenPos

namespace Q484.PackSeven
open MeasureTheory Filter

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E →ₗᵢ[ℝ] Lp ℂ 2 μ) (S : E → X → ℂ)
    (rep : ∀ u, n6LpRep J u (S u))

include J rep in
/-- N6Kodaira 在 n6AtlasGlobalAdjoint 的 inj 位代入实际等距嵌入 J
及同一测度下的原截面代表 S，父卡须证明 rep。 -/
theorem n6AtlasLpFaithful : Function.Injective S := by
  intro u v h
  apply J.injective
  apply Lp.ext
  have hu := (rep u).2
  rw [h] at hu
  exact hu.symm.trans (rep v).2

include J rep in
/-- 回接 n6AtlasGlobalAdjoint 的 zero 位。父卡还须落实体积测度
在非空开集上的正性和截面范数连续性，无需任何代表的相位连续。 -/
theorem n6AtlasLpZero [TopologicalSpace X] [μ.IsOpenPosMeasure]
    (hnorm : ∀ u, Continuous (fun x => ‖S u x‖)) : S 0 = 0 := by
  have h := (rep 0).2
  rw [map_zero] at h
  have hz : S 0 =ᵐ[μ] 0 := h.trans (Lp.coeFn_zero ℂ 2 μ)
  have ha : (fun x => ‖S 0 x‖) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz] with x hx
    change S 0 x = 0 at hx
    exact norm_eq_zero.mpr hx
  have he := Measure.eq_of_ae_eq ha (hnorm 0) continuous_const
  funext x
  exact norm_eq_zero.mp (congrFun he x)

#print axioms n6AtlasLpFaithful
#print axioms n6AtlasLpZero
end Q484.PackSeven
