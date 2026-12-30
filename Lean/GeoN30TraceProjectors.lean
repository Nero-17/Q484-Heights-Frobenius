import Mathlib

namespace GeoN30TraceProjectors

theorem traceProjectors {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (A : Module.End k V) (a : k) (hd : Module.finrank k V = 2)
    (hsq : ∀ x, A (A x) = (a ^ 2) • x) (hsep : a ≠ -a)
    (hns : ∀ c : k, ¬ ∀ x : V, A x = c • x) :
    ∃ b : Module.Basis (Fin 2) k V,
      A.HasEigenvector a (b 0) ∧ A.HasEigenvector (-a) (b 1) := by
  classical
  have getVec : ∀ c : k, c ^ 2 = a ^ 2 → ∃ v, A.HasEigenvector c v := by
    intro c hc
    obtain ⟨x, hx⟩ := not_forall.mp (hns (-c))
    refine ⟨A x + c • x, Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [map_add, map_smul, hsq, smul_add, smul_smul, ← sq, hc, add_comm]
    · intro hz
      apply hx
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz
  obtain ⟨v, hv⟩ := getVec a rfl
  obtain ⟨w, hw⟩ := getVec (-a) (neg_sq a)
  let μ : Fin 2 → k := ![a, -a]
  let f : Fin 2 → V := ![v, w]
  have hinj : Function.Injective μ := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hsep h).elim
    · exact (hsep h.symm).elim
    · rfl
  have he : ∀ i, A.HasEigenvector (μ i) (f i) := by
    intro i
    fin_cases i
    · exact hv
    · exact hw
  have hi := A.eigenvectors_linearIndependent' μ hinj f he
  have hcard : Fintype.card (Fin 2) = Module.finrank k V := by simp [hd]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi hcard, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨hv, hw⟩

end GeoN30TraceProjectors
