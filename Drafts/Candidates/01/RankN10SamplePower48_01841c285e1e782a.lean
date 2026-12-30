import Q484.Criterion.SampleLifts
import Q484.Smooth.Ideal
import Q484.Upper.NodeLocal

namespace Q484.TraceFull
open NumberField Q484.Smooth Q484.Upper Q484.Criterion Q484.Spectral
open scoped NumberField

theorem n10SamplePower48 :
    ∀ {F U V L : Type} [Field F] [NumberField F] (q t : ℕ) (ξ : F)
    (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (sample : ↥places → L → Matrix U V F)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (sample v i r s))
    (T : Ideal (𝓞 F) → L → ((Fin t → U) × (Fin t → V)) → F)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, sample v i (r k) (s k))
    (valid : Ideal (𝓞 F) → L → F → Prop)
    (select : ∀ v ∈ places, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q (nodeRing F) (T v i) ∧ valid v i z)
    (c : Ideal (𝓞 F) → L → F),
    (∀ (v : ↥places) i (m : Ideal (𝓞 F)), m.IsMaximal → ∀ x ∈ den v i ^ t,
      ∀ u : 𝓞 F, u ∉ m → algebraMap (𝓞 F) F x / algebraMap (𝓞 F) F u ∈
        sampleDenominator (nodeRing F m) (T v.val i)) ∧
    ∃ lift : Ideal (𝓞 F) → L → F,
      (∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ v ∈ places, v ≠ m → ∀ i,
        localMultiple (2 ^ q) (sampleDenominator (nodeRing F m) (T v i) : Set F) (lift v i)) ∧
      (∀ m : Ideal (𝓞 F), m ∈ places → m.IsMaximal → ∀ i,
        localMultiple (2 ^ q) (sampleDenominator (nodeRing F m) (T m i) : Set F) (ξ * c m i - lift m i)) ∧
      ∀ v ∈ places, ∀ i, valid v i (lift v i) := by
  intro F U V L _ _ q t ξ places hs sample den hneD clear T ht valid select c
  have powerClear (v : ↥places) (i : L) (j : (Fin t → U) × (Fin t → V)) :
      IdealClears (den v i ^ t) (T v.val i j) := by
    obtain ⟨r,s⟩ := j
    rw [ht v i r s]
    exact idealClearsFinProduct _ (fun k => clear v i (r k) (s k))
  constructor
  · intro v i m hm x hx u hu j
    obtain ⟨y,hy⟩ := powerClear v i j x hx
    rw [div_mul_eq_mul_div,hy]
    exact nodeRing_loc F m hm y u hu
  · refine selected_grid_lifts q ξ places (nodeRing F)
      (fun m v i => sampleDenominator (nodeRing F m) (T v i))
      (split_modulus q places (nodeRing F)
        (fun m v (i : L) => sampleDenominator (nodeRing F m) (T v i)) hs
        (clear_sample_modulus q places (nodeRing F)
          (fun m v (i : L) => sampleDenominator (nodeRing F m) (T v i))
          (nodeRing_loc F) ?_))
      (fun v i => sampleShift q (nodeRing F) (T v i))
      (fun v _ i _ hz m hm => hz m hm) valid select c
    intro v hv i
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show den ⟨v,hv⟩ i ^ t ≠ ⊥ from pow_ne_zero t (hneD ⟨v,hv⟩ i))
    refine ⟨x,hx0,?_⟩
    intro m _ j
    obtain ⟨y,hy⟩ := powerClear ⟨v,hv⟩ i j x hx
    rw [hy]
    exact nodeRing_mem F m y

end Q484.TraceFull
