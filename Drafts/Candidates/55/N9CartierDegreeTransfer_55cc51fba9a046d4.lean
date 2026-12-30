import Mathlib

namespace Q484.Local

theorem n9CartierDegreeTransfer :
  ∀ {J : Type} (a m N : ℕ) (hm : m ≤ a) (hN : 0 < N)
    (P : ℕ → Finset J) (n : ℕ → J → ℕ)
    (l : ℕ → J → J → ℕ) (d : J → ℕ)
    (hrec : ∀ i < m, ∀ D ∈ P (i+1),
      n (i+1) D = ∑ R ∈ P i, n i R * l i R D)
    (hstep : ∀ i < m, ∀ R ∈ P i,
      (∑ D ∈ P (i+1), l i R D * d D) = N^2 * d R)
    (hpoint : ∀ D ∈ P m, d D = 1),
    (∀ i ≤ m, (∑ R ∈ P i, n i R * d R) =
      (∑ R ∈ P 0, n 0 R * d R) * N^(2*i)) ∧
    (∑ D ∈ P m, n m D) ≤ (∑ R ∈ P 0, n 0 R * d R) * N^(2*a) := by
  intro J a m N hm hN P n l d hrec hstep hpoint
  have exactDegree : ∀ i ≤ m, (∑ R ∈ P i, n i R * d R) =
      (∑ R ∈ P 0, n 0 R * d R) * N^(2*i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ i ih =>
      intro hi
      have hlt : i < m := hi
      calc
        (∑ D ∈ P (i+1), n (i+1) D * d D) =
            ∑ D ∈ P (i+1), ∑ R ∈ P i, n i R * (l i R D * d D) := by
              refine Finset.sum_congr rfl ?_
              intro D hD
              rw [hrec i hlt D hD, Finset.sum_mul]
              exact Finset.sum_congr rfl fun R _ => Nat.mul_assoc _ _ _
        _ = ∑ R ∈ P i, ∑ D ∈ P (i+1), n i R * (l i R D * d D) :=
              Finset.sum_comm
        _ = ∑ R ∈ P i, n i R * d R * N^2 := by
              refine Finset.sum_congr rfl ?_
              intro R hR
              rw [← Finset.mul_sum, hstep i hlt R hR]
              ring
        _ = (∑ R ∈ P 0, n 0 R * d R) * N^(2*(i+1)) := by
              rw [← Finset.sum_mul, ih hlt.le, Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_assoc]
  refine ⟨exactDegree, ?_⟩
  calc
    (∑ D ∈ P m, n m D) = ∑ D ∈ P m, n m D * d D := by
      refine Finset.sum_congr rfl ?_
      intro D hD
      rw [hpoint D hD, Nat.mul_one]
    _ = (∑ R ∈ P 0, n 0 R * d R) * N^(2*m) := exactDegree m le_rfl
    _ ≤ (∑ R ∈ P 0, n 0 R * d R) * N^(2*a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.mul_le_mul_left 2 hm))

end Q484.Local
