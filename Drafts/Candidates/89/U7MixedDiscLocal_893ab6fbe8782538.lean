import Q484.ReceivingFull.MixedRename
import Q484.Local.DiscCoefficient
import Q484.Local.DiscLetterGauss

namespace Q484.ReceivingFull
open Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical

theorem u7MixedDiscLocal : ∀ {dim n l : ℕ} {T F L I : Type} [Field F] [NormedField L]
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (σ : F →+* L) (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : F) (A J D : ℕ) (q : MvPolynomial I F)
    (a : I → (Fin l → ℕ) → F) (δ H M : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H) (hx : ‖σ x‖ ≤ 1)
    (hdeg : q.totalDegree ≤ D)
    (ha : ∀ u k, ‖σ (a u k)‖ * δ ^ (∑ i, k i) ≤ H)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (j : Fin l → ℕ) (m : (Fin n ⊕ T) →₀ ℕ),
    ‖σ ((Q484.ReceivingFull.mixedDiscJet e h x A J
      (Q484.Local.letterCoeff q a) j).coeff m)‖ ≤ M * H ^ D / δ ^ (A + J) := by
  intro dim n l T F L I _ _ e h σ ultra x A J D q a δ H M hd hd1 hH hx hdeg ha hq j m
  have hM : 0 ≤ M := (norm_nonneg _).trans (hq 0)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hb : 0 ≤ M * H ^ D / δ ^ (A + J) := by positivity
  have hp (k : Fin l → ℕ) :
      ‖σ (letterCoeff q a k)‖ * δ ^ (∑ i, k i) ≤ M * H ^ D :=
    (discLetterGauss σ ultra q a hd.le hH ha hq k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hdeg) hM)
  have hc (b : (Fin dim ⊕ (Fin dim × Fin dim)) →₀ ℕ) :
      ‖σ ((discJet h x A J (letterCoeff q a) j).coeff b)‖ ≤ M * H ^ D / δ ^ (A + J) := by
    rw [← MvPolynomial.coeff_map, discJet_map]
    exact discCoefficient h (σ x) (σ ∘ letterCoeff q a) A J ultra hd hd1 hx hp j b
  unfold mixedDiscJet
  by_cases hz : (rename e (zeroSpecialize (discJet h x A J (letterCoeff q a) j))).coeff m = 0
  · rw [hz, map_zero, norm_zero]
    exact hb
  obtain ⟨b, rfl, _⟩ := coeff_rename_ne_zero e _ m hz
  rw [coeff_rename_mapDomain e e.injective, zeroSpecialize_coeff]
  suffices ∀ s : Finset ((Fin dim ⊕ (Fin dim × Fin dim)) →₀ ℕ),
      ‖σ (∑ z ∈ s, if zeroSpecializeKeep z b then
        (discJet h x A J (letterCoeff q a) j).coeff z else 0)‖ ≤
        M * H ^ D / δ ^ (A + J) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert z s hz ih =>
    rw [Finset.sum_insert hz, map_add]
    refine (ultra _ _).trans (max_le ?_ ih)
    split
    · exact hc z
    · simpa using hb

end Q484.ReceivingFull
