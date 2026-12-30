import Q484.Height.Jets

namespace Q484.Height

theorem n17FactorialSplit {ι : Type} (s : Finset ι) (orders : ι → List ℕ)
    (k : ι → ℕ) (c H J : ℕ)
    (positive : ∀ i ∈ s, ∀ h ∈ orders i, 0 < h)
    (hH : (∑ i ∈ s, (orders i).sum) ≤ H)
    (hJ : (∑ i ∈ s, k i) ≤ J) :
    (∏ i ∈ s, (((orders i).map (fun h => (c * h).factorial)).prod *
      (orders i).length.factorial * (k i).factorial)) ∣
      ((c + 1) * H).factorial * J.factorial := by
  classical
  have combine (f : ι → ℕ) (t : Finset ι) :
      (∏ i ∈ t, (f i).factorial) ∣ (∑ i ∈ t, f i).factorial := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact dvd_trans (mul_dvd_mul (dvd_refl _) ih)
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  rw [Finset.prod_mul_distrib]
  refine mul_dvd_mul ?_ ((combine k s).trans (Nat.factorial_dvd_factorial hJ))
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun i => ((c + 1) * (orders i).sum).factorial) (fun i hi =>
    jet_exp_denom (orders i) c (positive i hi))) ?_
  refine dvd_trans (combine (fun i => (c + 1) * (orders i).sum) s) ?_
  rw [← Finset.mul_sum]
  exact Nat.factorial_dvd_factorial (Nat.mul_le_mul_left _ hH)

end Q484.Height
