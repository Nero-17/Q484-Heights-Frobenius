import Q484.Tensor.Rank

namespace Q484.Tensor
open scoped Classical

theorem earlyN5CorrectionPayment146 {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    {s U r₁ : ℕ} (corr : Fin s × Bool → Matrix X X K)
    (hrank : ∀ t (v : K →+* ℂ), ((corr t).map v).rank ≤ r₁)
    (hr : r₁ ≤ Fintype.card X / (2 * U^500))
    (v v' : K →+* ℂ) (z z' : Fin s → Bool) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let C := fun i => (corr (i, z i)).map v
    let D := fun i => (corr (i, z' i)).map v'
    (p.map (fun i => (C i - C i).rank)).sum = 0 ∧
    (p.map (fun i => (C i - 0).rank)).sum ≤ s * r₁ ∧
    s * r₁ ≤ s * (Fintype.card X / (2 * U^500)) ∧
    (p.map (fun i => (C i - D i).rank)).sum ≤ s * (2 * r₁) := by
  intro p C D
  have length : p.length = s := by simp [p]
  have total (f : Fin s → ℕ) (r : ℕ) (h : ∀ i, f i ≤ r) (q : List (Fin s)) :
      (q.map f).sum ≤ q.length * r := by
    induction q with
    | nil => simp
    | cons i q ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (q.length * r)]
      exact Nat.add_le_add (h i) ih
  refine ⟨?_, ?_, Nat.mul_le_mul_left s hr, ?_⟩
  · apply Nat.eq_zero_of_le_zero
    exact (total (fun i => (C i - C i).rank) 0 (fun i => by simp [Matrix.rank_zero]) p).trans_eq (Nat.mul_zero _)
  · apply le_trans (total (fun i => (C i - 0).rank) r₁ (fun i => by
      rw [sub_zero]
      exact hrank (i, z i) v) p)
    rw [length]
  · have h (i : Fin s) : (C i - D i).rank ≤ 2 * r₁ := by
      have hn : (-D i).rank ≤ (D i).rank := by
        simpa only [neg_mul, Matrix.one_mul] using
          (Matrix.rank_mul_le_right (-1 : Matrix X X ℂ) (D i))
      rw [sub_eq_add_neg, two_mul]
      exact (rankSumBound _ _).trans (Nat.add_le_add (hrank (i, z i) v)
        (hn.trans (hrank (i, z' i) v')))
    exact (total _ _ h p).trans_eq (by rw [length])

end Q484.Tensor
