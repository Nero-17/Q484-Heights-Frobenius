import JMapN50GaussianPositiveShift
import Q484.Spectral.WeightedChain

open Q484.Spectral Polynomial
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem Q484.Spectral.n50GaussianWeightedBackend :
open Q484.Spectral Polynomial in
∀ (n d t L kL : ℕ) (U A : ℝ) (J : Type) [Fintype J]
    (C H : J → Type) [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (poly : J → Polynomial GaussianInt)
    (M : ∀ v, (Fin n → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) (Polynomial GaussianInt))
    (left : ∀ v, Matrix (EndIndex n d) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex n d) (Polynomial GaussianInt))
    (l m r : J → ℕ) (s : ChainEntries n d t → Finset ℤ)
    (c : ChainEntries n d t → ℤ → ℤ),
    let P : ChainEntries n d t → Polynomial GaussianInt :=
      fun j => ∑ v, weightedChain (poly v) (M v) (left v) (right v) j
    let P' : ChainEntries n d t → Polynomial GaussianInt :=
      fun j => ∑ v, weightedChain (Polynomial.X * poly v) (M v) (left v) (right v) j
    40 ≤ U → L ≤ 2^kL → (kL : ℝ) ≤ A * U →
    (∀ v, (poly v).natDegree + t * (l v + n*m v + r v) ≤ 2*L) →
    (∀ j, s j = gaussianSupport L (P j)) →
    (∀ j, ∀ k ∈ s j, c j k = gaussianRealCoeff L (P j) k) →
    L+1 ≤ 2^(kL+1) ∧ ((kL+1 : ℕ) : ℝ) ≤ (A+1)*U ∧
    (∀ v, (Polynomial.X * poly v).natDegree + t * (l v + n*m v + r v) ≤ 2*(L+1)) ∧
    (∀ j, P' j = Polynomial.X * P j) ∧
    (∀ j, s j = gaussianSupport (L+1) (P' j)) ∧
    (∀ j, (fun k : ℤ => if k ∈ s j then c j k else 0) = gaussianRealCoeff (L+1) (P' j)) := by
  intro n d t L kL U A J _ C H _ _ _ _ poly M left right l m r s c P P' hu hL hn budget hs hc
  have shift (j : ChainEntries n d t) : P' j = Polynomial.X * P j := by
    unfold P' P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    unfold weightedChain
    exact mul_assoc _ _ _
  refine ⟨?_, ?_, ?_, shift, ?_, ?_⟩
  · rw [pow_succ]
    have hpos : 0 < (2 : ℕ)^kL := by positivity
    omega
  · push_cast
    linarith
  · intro v
    have hdeg := Polynomial.natDegree_mul_le (Polynomial.X : Polynomial GaussianInt) (poly v)
    rw [Polynomial.natDegree_X] at hdeg
    have hv := budget v
    omega
  · intro j
    rw [shift j]
    exact (hs j).trans (n50GaussianPositiveShift L (P j)).1.symm
  · intro j
    rw [shift j, (n50GaussianPositiveShift L (P j)).2]
    funext k
    by_cases hk : k ∈ s j
    · have hk' : k ∈ gaussianSupport L (P j) := (hs j) ▸ hk
      rw [if_pos hk, if_pos hk']
      exact hc j k hk
    · have hk' : k ∉ gaussianSupport L (P j) := (hs j) ▸ hk
      rw [if_neg hk, if_neg hk']
