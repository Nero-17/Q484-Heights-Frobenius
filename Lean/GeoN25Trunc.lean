import Mathlib

namespace Q484.Height.GeoN25

/-- On a tensor monomial the retained factors are chosen independently.
The fixed pair is unchanged throughout. -/
theorem truncateUnion {ι K : Type*} [CommMonoid K] [DecidableEq ι]
    (s t : Finset ι) (full retained : ι → K) :
    (fun i => if i ∈ s then retained i else if i ∈ t then retained i else full i) =
      (fun i => if i ∈ t ∪ s then retained i else full i) := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

/-- The partial-sum Gauss bounds and individual transport tails come from
N24 on the same smaller disks at the same parameter. -/
theorem tensorTail {ι K : Type*} [NormedField K]
    (full retained : ι → K) (R ε : ℝ) (hr : 1 ≤ R) (he : 0 ≤ ε)
    (gauss : ∀ i, ‖full i‖ ≤ R) (partialGauss : ∀ i, ‖retained i‖ ≤ R)
    (tail : ∀ i, ‖full i - retained i‖ ≤ ε) (s : Finset ι) :
    ‖(∏ i ∈ s, full i) - ∏ i ∈ s, retained i‖ ≤
      (s.card : ℝ) * ε * R ^ s.card := by
  classical
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  have aux (t : Finset ι) : ‖∏ i ∈ t, retained i‖ ≤ R ^ t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert b t hb ht =>
      rw [Finset.prod_insert hb, norm_mul, Finset.card_insert_of_notMem hb, pow_succ, mul_comm (R ^ t.card)]
      exact mul_le_mul (partialGauss b) ht (norm_nonneg _) hr0
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp := aux s
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have split : full a * (∏ i ∈ s, full i) - retained a * (∏ i ∈ s, retained i) =
        full a * ((∏ i ∈ s, full i) - ∏ i ∈ s, retained i) +
          (full a - retained a) * (∏ i ∈ s, retained i) := by ring
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ ≤ R * ((s.card : ℝ) * ε * R ^ s.card) + ε * R ^ s.card :=
        add_le_add (mul_le_mul (gauss a) ih (norm_nonneg _) hr0)
          (mul_le_mul (tail a) hp (norm_nonneg _) he)
      _ ≤ R * ((s.card : ℝ) * ε * R ^ s.card) + ε * R ^ s.card * R :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hr)
      _ = _ := by ring

end Q484.Height.GeoN25
