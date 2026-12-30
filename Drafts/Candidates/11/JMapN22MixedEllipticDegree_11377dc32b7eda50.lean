import Q484.CrystalFull.JetElliptic
import Q484.CrystalFull.JetDegree
namespace Q484.CrystalFull
open MvPolynomial
set_option maxHeartbeats 2400000
theorem n22MixedEllipticDegree :
∀ (ι σ K : Type) [Fintype ι] [Field K] [CharZero K]
  (c : K) (v w : ι → σ → K)
  (P : MvPolynomial (ι × Fin 3) K) (J : ℕ) (word : List σ) (_ : word.length < J),
  let V : σ → ι × Fin 3 → MvPolynomial (ι × Fin 3) K :=
    fun j i => match i with
      | (a,0) => X (a,1) * C (v a j)
      | (a,1) => (6 * X (a,0) ^ 2 - C c) * C (v a j)
      | (a,2) => X (a,0) * C (v a j) + C (w a j)
  let Q := word.foldl (fun R j => polynomialField (V j) R) P
  Q.totalDegree ≤ P.totalDegree + word.length ∧ Q.totalDegree < P.totalDegree + J := by
  intro ι σ K _ _ _ c v w P J word hj V Q
  classical
  have hd (j : σ) (i : ι × Fin 3) :
      (polynomialField (V j) (X i)).totalDegree ≤ 1 + 1 := by
    rw [polynomialField_X]
    obtain ⟨a,i⟩ := i
    fin_cases i
    · change (X (a,(1 : Fin 3)) * C (v a j) : MvPolynomial (ι × Fin 3) K).totalDegree ≤ 1 + 1
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_X, totalDegree_C]
      decide
    · change ((6 * X (a,(0 : Fin 3)) ^ 2 - C c) * C (v a j) : MvPolynomial (ι × Fin 3) K).totalDegree ≤ 1 + 1
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, Nat.add_zero]
      apply (totalDegree_sub_C_le _ _).trans
      have h6 : (6 : MvPolynomial (ι × Fin 3) K) = C (6 : K) := (_root_.map_ofNat (C : K →+* MvPolynomial (ι × Fin 3) K) 6).symm
      rw [h6]
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, Nat.zero_add]
      apply (totalDegree_pow _ _).trans
      simp only [totalDegree_X]
      <;> decide
    · change (X (a,(0 : Fin 3)) * C (v a j) + C (w a j) : MvPolynomial (ι × Fin 3) K).totalDegree ≤ 1 + 1
      apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_X, totalDegree_C]
        decide
      · rw [totalDegree_C]
        decide
  have bound (l : List σ) (R : MvPolynomial (ι × Fin 3) K) :
      (l.foldl (fun T j => polynomialField (V j) T) R).totalDegree ≤ R.totalDegree + l.length := by
    induction l generalizing R with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons, List.length_cons]
      apply (ih _).trans
      have h := horizontal_degree (polynomialField (V j)) (k := 1) (hd j) R
      omega
  exact ⟨bound word P, lt_of_le_of_lt (bound word P) (Nat.add_lt_add_left hj _)⟩
end Q484.CrystalFull
