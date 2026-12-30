import Q484.CrystalFull.JetHeightMany

namespace Q484.CrystalFull
open MvPolynomial

theorem n22SpecializeWeightedDegree (ι σ F : Type) [Field F] (w : σ → F)
    (P : MvPolynomial (JetManyCoordinates ι σ) F) (D : ℕ)
    (h : ∀ m ∈ P.support, (∑ i ∈ m.support, m i * (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) i)) ≤ D) :
    (aeval (jetManyVars w) P).totalDegree ≤ D := by
  classical
  have hv (i : JetManyCoordinates ι σ) :
      (jetManyVars w i).totalDegree ≤ Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) i := by
    rcases i with i | b
    · simp [jetManyVars]
    cases b <;> simp [jetManyVars]
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (P.coeff d) : MvPolynomial (ι × Fin 3) F).totalDegree +
    (∏ i ∈ d.support, jetManyVars w i ^ d i).totalDegree ≤ _
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (h d hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

end Q484.CrystalFull
