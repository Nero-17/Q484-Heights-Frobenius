import Q484.HeightFull.HValueCommonLaw
import Q484.HeightFull.HValueReceiveLaw

namespace Q484.Native1421
open Q484.HeightGrid Q484.HeightDisk PowerSeries

theorem hp17ShiftCoords {K L : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L] (g : K →+* L)
    (x y b g₂ : K) (u v : L) :
    let F := initialX x y b g₂
    let G := initialY x y b g₂
    let B := initialB x y b g₂
    let Xg := PowerSeries.map g (PowerSeries.mk F)
    let Yg := PowerSeries.map g (PowerSeries.mk G)
    let Bg := PowerSeries.map g (PowerSeries.mk B)
    HJet F G B g₂ ∧
    (PowerSeries.coeff 0 Xg = g x ∧ PowerSeries.coeff 0 Yg = g y ∧
      PowerSeries.coeff 0 Bg = g b) ∧
    (∀ n : ℕ, PowerSeries.coeff n Xg = g (F n) ∧
      PowerSeries.coeff n Yg = g (G n) ∧ PowerSeries.coeff n Bg = g (B n)) ∧
    jetShift (fun n => PowerSeries.coeff n Xg) u = jetShift (g ∘ F) u ∧
    jetShift (fun n => PowerSeries.coeff n Yg) u = jetShift (g ∘ G) u ∧
    jetShiftB (fun n => PowerSeries.coeff n Bg) u v = jetShiftB (g ∘ B) u v := by
  intro F G B Xg Yg Bg
  obtain ⟨jet, hx, hy, hb⟩ := initial_spec x y b g₂
  have mapCoeffs (a : ℕ → K) :
      (fun n => PowerSeries.coeff n (PowerSeries.map g (PowerSeries.mk a))) = g ∘ a := by
    funext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Function.comp_apply]
  have fx : (fun n => PowerSeries.coeff n Xg) = g ∘ F := mapCoeffs F
  have fy : (fun n => PowerSeries.coeff n Yg) = g ∘ G := mapCoeffs G
  have fb : (fun n => PowerSeries.coeff n Bg) = g ∘ B := mapCoeffs B
  refine ⟨jet, ⟨(congrFun fx 0).trans (congrArg g hx),
    (congrFun fy 0).trans (congrArg g hy), (congrFun fb 0).trans (congrArg g hb)⟩,
    fun n => ⟨congrFun fx n, congrFun fy n, congrFun fb n⟩,
    congrArg (fun a => jetShift a u) fx, congrArg (fun a => jetShift a u) fy,
    congrArg (fun a => jetShiftB a u v) fb⟩

end Q484.Native1421
