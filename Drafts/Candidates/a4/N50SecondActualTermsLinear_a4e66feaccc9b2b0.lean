import Q484.Main.WordFieldSize
import Q484.Quant.DiscPlaces
import Q484.Division.MarkedAbove
import Q484.Scales.ULimit

namespace Q484.TraceFull
open Q484.Scales Filter NumberField
open scoped Classical NumberField

theorem n50SecondActualTermsLinear {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (e : ℕ) (B A : ℝ) :
    ∀ᶠ n in atTop,
      let U := auxU k (m n)
      ∀ (F L : Type) [Field F] [NumberField F] [Fintype L]
        (p : ℕ) [Fact p.Prime] (places : Finset (Ideal (𝓞 F))),
        (∀ v ∈ places, v.IsMaximal) →
        (∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)})) →
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B*(m n:ℝ)^e →
        (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*(U:ℝ)) →
        places.card ≤ Module.finrank ℚ F ∧
        (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) ≤ (2:ℝ)^((A+2)*(U:ℝ)) := by
  filter_upwards [Q484.Main.word_field_size h hk e B,
    h.m_top.eventually (grid_size hk (e+1))] with n hfield hgrid
  intro U F L _ _ _ p hp places hs hover hf hl
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := Q484.Division.intPrime_isMaximal hp.out
  have hv := Q484.Quant.disc_places p F (by simp [hp.out.ne_zero]) places
    (fun v hmem => ⟨(hs v hmem).isPrime, hover v hmem⟩)
  refine ⟨hv, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, AlgHom.card,
    Nat.cast_mul, Nat.cast_mul]
  have hd : (Module.finrank ℚ F : ℝ) ≤ (2:ℝ)^(U:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast ((hfield F hf).1.trans hgrid)
  have hv' : (places.card:ℝ) ≤ (2:ℝ)^(U:ℝ) := (Nat.cast_le.mpr hv).trans hd
  have hb := mul_le_mul hv' (mul_le_mul hl hd (by positivity) (by positivity))
    (by positivity) (by positivity)
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)] at hb
  rw [show (A + 2) * (U : ℝ) = U + (A * U + U) by ring]
  exact hb

end Q484.TraceFull
