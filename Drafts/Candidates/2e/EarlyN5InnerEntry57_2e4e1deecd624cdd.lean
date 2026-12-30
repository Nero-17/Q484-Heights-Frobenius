import Q484.Compression.BoxRank
import Q484.Compression.ProjectedRank
import Q484.Compression.BoxLayer

namespace Q484.Compression
open MvPolynomial

theorem earlyN5InnerEntry57 {σ : Type} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m J : ℕ) (A B : Matrix σ σ ℂ)
    (fa : ∀ x ∈ full, linearFormSub A x = X x)
    (fb : ∀ x ∈ full, linearFormSub B x = X x) (h : B * A = 1)
    (p : MvPolynomial σ ℂ) :
    let K := J + full.card * (m-1)
    let keep := fun i : ExponentBox full m K => blockDegree fullᶜ i.val
    let C := boxMatrix full m K (subEnd A)
    let D := boxMatrix full m K (subEnd B)
    let M := boxMatrix full m K (polyMul p)
    let U := boxMatrix full m K (polyMul (aeval (linearFormSub A) p))
    ∀ i j : RetainedBox full m J, blockDegree fullᶜ i.val.val + full.card * (m-1) < J →
      properRestriction keep J U i j =
        (properRestriction keep J C * properRestriction keep J M * properRestriction keep J D) i j := by
  intro K keep C D M U i j hi
  let P : Matrix (ExponentBox full m K) (ExponentBox full m K) ℂ := properProjection keep J
  have row : ∀ t, (C * P) i.val t = C i.val t := by
    intro t
    by_cases ht : keep t < J
    · simp [P, properProjection, Matrix.mul_diagonal, ht]
    · have hz : C i.val t = 0 := by
        by_contra hn
        have transfer := linearSubstitution_transfer A (ExponentBox.inclusion full m K)
          full i.val t hn
        simp only [ExponentBox.inclusion_apply] at transfer
        have width : blockDegree full i.val.val ≤ full.card * (m-1) := by
          calc
            blockDegree full i.val.val ≤ ∑ _x ∈ full, (m-1) := by
              apply Finset.sum_le_sum
              intro x hx
              have := i.val.full_lt x hx
              omega
            _ = _ := by simp
        change ¬ blockDegree fullᶜ t.val < J at ht
        omega
      simp [P, properProjection, Matrix.mul_diagonal, hz]
  have inv : C * D = 1 := box_inverse full m K A B fa h
  have act : C * M = U * C := box_conjugate full m K A fa p
  have stable : P * D * P = D * P := box_preserves_projection full m K J B fb
  have col : ∀ t, (P * D) t j.val = D t j.val := by
    intro t
    have hj : keep j.val < J := j.property
    have hc := congrArg (fun W : Matrix (ExponentBox full m K) (ExponentBox full m K) ℂ =>
      W t j.val) stable
    change ((P * D) * P) t j.val = (D * P) t j.val at hc
    simpa only [P, properProjection, Matrix.mul_diagonal, if_pos hj, mul_one] using hc
  rw [properRestriction_mul, properRestriction_mul]
  change U i.val j.val = (C * P * M * P * D) i.val j.val
  have exactAct : C * M * D = U := by rw [act, Matrix.mul_assoc, inv, Matrix.mul_one]
  calc
    U i.val j.val = (C * M * D) i.val j.val := by rw [exactAct]
    _ = (C * P * M * P * D) i.val j.val := by
      rw [Matrix.mul_assoc (C * P * M) P D, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [col, Matrix.mul_apply, Matrix.mul_apply]
      simp only [row]

end Q484.Compression
