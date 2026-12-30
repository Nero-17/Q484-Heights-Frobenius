import Q484.Local.MaximalDen

namespace Q484.Quant
open Q484.Smooth Q484.Local NumberField
open scoped NumberField

theorem ft10SamplePricedClear {F U V : Type} [Field F] [NumberField F]
    (X : U × V → F) (I : Ideal (𝓞 F)) (hI : I = maximalDen X)
    (c₀ d k T p m : ℕ) (B H : ℝ) (hc : 0 < c₀) (hd : d = c₀ ^ k)
    (hne : I ≠ ⊥) (x : Fin T → F) (z : Fin p → U × V)
    (hx : ∀ i, ∃ b : 𝓞 F, (d : F) * x i = algebraMap (𝓞 F) F b)
    (hy : IdealClears (I ^ p) (∏ j, X (z j)))
    (joint : ∀ J : Ideal (𝓞 F), J ≠ ⊥ → ∀ y : F,
      (∀ i, ∃ b : 𝓞 F, (d : F) * x i = algebraMap (𝓞 F) F b) →
      IdealClears (J ^ p) y →
      (Ideal.span {(d : 𝓞 F)}) ^ T * J ^ p ≠ ⊥ ∧
      IdealClears ((Ideal.span {(d : 𝓞 F)}) ^ T * J ^ p) ((∏ i, x i) * y))
    (hlog : Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ))
    (hprice : normalizedLogNorm I / Real.log 2 ≤ H)
    (price : 0 < c₀ → d = c₀ ^ k → Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ) →
      normalizedLogNorm I / Real.log 2 ≤ H →
      normalizedLogNorm ((Ideal.span {(d : 𝓞 F)}) ^ T * maximalDen X ^ p) / Real.log 2 ≤
        (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ))) / Real.log 2 + (p : ℝ) * H) :
    let D := (Ideal.span {(d : 𝓞 F)}) ^ T * I ^ p
    let Y := (∏ i, x i) * ∏ j, X (z j)
    D ≠ ⊥ ∧ IdealClears D Y ∧
      maximalDen (fun _ : Unit => Y) ≠ ⊥ ∧
      normalizedLogNorm (maximalDen (fun _ : Unit => Y)) / Real.log 2 ≤
        (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ))) / Real.log 2 + (p : ℝ) * H := by
  intro D Y
  obtain ⟨hn, hclear⟩ := joint I hne _ hx hy
  have hsingle : ∀ u : Unit, IdealClears D ((fun _ : Unit => Y) u) := fun _ => hclear
  refine ⟨hn, hclear, maximalDen_ne_bot (fun _ : Unit => Y) hn hsingle, ?_⟩
  refine (div_le_div_of_nonneg_right (maximalDen_logNorm_le (fun _ : Unit => Y) hn hsingle)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans ?_
  have h := price hc hd hlog hprice
  rw [← hI] at h
  exact h

end Q484.Quant
