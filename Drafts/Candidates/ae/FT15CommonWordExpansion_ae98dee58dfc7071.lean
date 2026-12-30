import Mathlib

namespace Q484.Tensor

theorem ft15CommonWordExpansion : ∀ {I F K : Type} [Fintype I] [CommSemiring F] [CommSemiring K]
    (p : MvPolynomial I F) (ρ : F →+* K),
    ∃ w : (I →₀ ℕ) → List I, (∀ d, (w d).length = ∑ i, d i) ∧
      ∀ x : I → K, MvPolynomial.eval₂ ρ x p =
        ∑ d ∈ p.support, ρ (MvPolynomial.coeff d p) * ((w d).map x).prod := by
  classical
  intro I F K instI instF instK p ρ
  have expand (d : I →₀ ℕ) (s : Finset I) :
      ∃ l : List I, l.length = ∑ i ∈ s, d i ∧
        ∀ x : I → K, (l.map x).prod = ∏ i ∈ s, x i ^ d i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨l, hl, he⟩ := ih
      refine ⟨List.replicate (d i) i ++ l, ?_, ?_⟩
      · simp [Finset.sum_insert hi, hl]
      · intro x
        simp [Finset.prod_insert hi, he, List.prod_replicate]
  choose w hw using fun d => expand d Finset.univ
  refine ⟨w, fun d => (hw d).1, ?_⟩
  intro x
  rw [MvPolynomial.eval₂_eq']
  exact Finset.sum_congr rfl fun d _ => congrArg (fun z => ρ (MvPolynomial.coeff d p) * z)
    ((hw d).2 x).symm

end Q484.Tensor
