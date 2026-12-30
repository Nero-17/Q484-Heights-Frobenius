import Q484.Local.MaximalDen

namespace Q484.Quant
open Q484.Smooth Q484.Local NumberField
open scoped NumberField Classical

theorem ft10SameFieldSample {F L U V A : Type} [Field F] [NumberField F] [Fintype L]
    (places : Finset (Ideal (𝓞 F))) (X : Ideal (𝓞 F) → L → U × V → F)
    (c₀ d k T p : ℕ) (hc : 0 < c₀) (hd : d = c₀ ^ k)
    (joint : ∀ (a b l t q : ℕ), 0 < a → b = a ^ l →
      ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∀ (x : Fin t → F) (y : F),
      (∀ i, ∃ r : 𝓞 F, (b : F) * x i = algebraMap (𝓞 F) F r) →
      IdealClears (I ^ q) y →
      (Ideal.span {(b : 𝓞 F)}) ^ t * I ^ q ≠ ⊥ ∧
      IdealClears ((Ideal.span {(b : 𝓞 F)}) ^ t * I ^ q) ((∏ i, x i) * y))
    (hG : (∏ v ∈ places, ∏ i, maximalDen (X v i)) ≠ ⊥)
    (hs : ∀ v ∈ places, ∀ i, maximalDen (X v i) ≠ ⊥ ∧
      ∀ z : Fin p → U × V, IdealClears (maximalDen (X v i) ^ p) (∏ j, X v i (z j)) ∧
        IdealClears ((∏ w ∈ places, ∏ l, maximalDen (X w l)) ^ p) (∏ j, X v i (z j)))
    (s : Finset A) (v : A → Ideal (𝓞 F)) (i : A → L) (z : A → Fin p → U × V)
    (x : A → Fin T → F) (hv : ∀ a ∈ s, v a ∈ places)
    (hx : ∀ a ∈ s, ∀ j, ∃ r : 𝓞 F, (d : F) * x a j = algebraMap (𝓞 F) F r) :
    let G := ∏ w ∈ places, ∏ l, maximalDen (X w l)
    let D := (Ideal.span {(d : 𝓞 F)}) ^ T
    let y := fun a => ∏ j, X (v a) (i a) (z a j)
    D * G ^ p ≠ ⊥ ∧
    (∀ a ∈ s, IdealClears (D * maximalDen (X (v a) (i a)) ^ p) ((∏ j, x a j) * y a) ∧
      IdealClears (D * G ^ p) ((∏ j, x a j) * y a)) ∧
    IdealClears (D * G ^ p) (∑ a ∈ s, (∏ j, x a j) * y a) := by
  intro G D y
  have hp : 0 < d := by rw [hd]; exact pow_pos hc k
  have hn : (Ideal.span {(d : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne'
  have hboth : ∀ a ∈ s, IdealClears (D * maximalDen (X (v a) (i a)) ^ p)
      ((∏ j, x a j) * y a) ∧ IdealClears (D * G ^ p) ((∏ j, x a j) * y a) := by
    intro a ha
    obtain ⟨hnz, hprod⟩ := hs (v a) (hv a ha) (i a)
    exact ⟨(joint c₀ d k T p hc hd _ hnz (x a) (y a) (hx a ha) (hprod (z a)).1).2,
      (joint c₀ d k T p hc hd G hG (x a) (y a) (hx a ha) (hprod (z a)).2).2⟩
  refine ⟨?_, hboth, IdealClears.sum fun a ha => (hboth a ha).2⟩
  change D * G ^ p ≠ 0
  exact mul_ne_zero (pow_ne_zero T hn) (pow_ne_zero p hG)

end Q484.Quant
