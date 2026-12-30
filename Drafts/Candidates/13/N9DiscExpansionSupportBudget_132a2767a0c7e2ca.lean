import Q484.Local.DiscGauss
namespace Q484.Local
theorem n9DiscExpansionSupportBudget : (open Q484.Local in
∀ {L : Type} [NormedField L] {n l J : ℕ}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : L)
    (v : Fin n → L) (P : (Fin l → ℕ) → L)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {M δ m : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ δ/2)
    (hP : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M)
    (cost : M / δ ^ J ≤ (2 : ℝ) ^ m),
    ∀ (j : Fin l → ℕ), (∑ i, j i) ≤ J → ∀ u : Fin n →₀ ℕ,
      ‖discExpansion h x v P j (fun i => u i)‖ * δ ^ (∑ i ∈ u.support, u i) ≤
        M / δ ^ (∑ i, j i) ∧
      M / δ ^ (∑ i, j i) ≤ (2 : ℝ) ^ m) := by
  intro L _ n l J h x v P ultra M δ m hd hd1 hx hv hP cost j hj u
  have hm : 0 ≤ M :=
    (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (hP 0)
  have hu : (∑ i ∈ u.support, u i) = ∑ i, u i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  constructor
  · rw [hu]
    exact discGauss h x v P j ultra hx
      (fun i => (hv i).trans ((half_le_self hd.le).trans hd1)) hm hd hd1 hP (fun i => u i)
  · exact (div_le_div_of_nonneg_left hm (pow_pos hd _)
      (pow_le_pow_of_le_one hd.le hd1 hj)).trans cost
end Q484.Local
