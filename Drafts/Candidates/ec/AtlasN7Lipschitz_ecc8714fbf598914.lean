import Q484.AddGauss.Series

open Filter Topology
namespace Q484.Main

theorem atlasN7Lipschitz {M : Type} [NontriviallyNormedField M] [CompleteSpace M]
    [IsUltrametricDist M] {n : ℕ} (b : (Fin n → ℕ) → M)
    (value : (Fin n → M) → M) {H r : ℝ} (hH : 0 ≤ H) (hr : 0 < r)
    (hb : ∀ m, ‖b m‖ * r ^ (∑ j, m j) ≤ H * (1/2 : ℝ) ^ (∑ j, m j))
    (series : ∀ z : Fin n → M, ‖z‖ ≤ r →
      Summable (fun m => ‖b m * ∏ j, z j ^ m j‖) ∧
      value z = ∑' m, b m * ∏ j, z j ^ m j)
    (l : Fin n → M) (hl : ‖l‖ ≤ r) (x : M) (hx : ‖x‖ ≤ 1) :
    ‖value (x • l) - value 0‖ ≤ H * ‖l‖ / r := by
  classical
  have hz : ‖x • l‖ ≤ ‖l‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have hb' (m : Fin n → ℕ) : ‖b m‖ * r ^ (∑ j, m j) ≤ H :=
    (hb m).trans (mul_le_of_le_one_right hH (pow_le_one₀ (by norm_num) (by norm_num)))
  have hs (z : Fin n → M) (h : ‖z‖ ≤ r) :
      HasSum (fun m => b m * ∏ j, z j ^ m j) (value z) := by
    rw [(series z h).2]
    exact (series z h).1.of_norm.hasSum
  have hlim := (hs (x • l) (hz.trans hl)).sub (hs 0 (by simpa using hr.le))
  have ht : Tendsto (fun s : Finset (Fin n → ℕ) =>
      ∑ m ∈ s, (b m * ∏ j, (x • l) j ^ m j - b m * ∏ j, (0 : Fin n → M) j ^ m j))
      atTop (𝓝 (value (x • l) - value 0)) := hlim
  apply le_of_tendsto ht.norm
  apply Eventually.of_forall
  intro s
  change ‖∑ m ∈ s, (b m * ∏ j, (x • l) j ^ m j - b m * ∏ j, (0 : Fin n → M) j ^ m j)‖ ≤ _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro m _
  by_cases hm : m = 0
  · subst m
    simpa using (show 0 ≤ H * ‖l‖ / r by positivity)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hm
  change m j ≠ 0 at hj
  have hdeg : 0 < ∑ i, m i :=
    (Nat.pos_of_ne_zero hj).trans_le (Finset.single_le_sum (f := m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hzero : (∏ i, (0 : Fin n → M) i ^ m i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  rw [hzero, mul_zero, sub_zero, mul_div_assoc]
  refine (Q484.AddGauss.series_term_bound b hr hb' (x • l) m).trans ?_
  apply mul_le_mul_of_nonneg_left _ hH
  have hq := div_le_div_of_nonneg_right hz hr.le
  exact (pow_le_pow_of_le_one (div_nonneg (norm_nonneg _) hr.le)
    ((div_le_one hr).mpr (hz.trans hl)) (show 1 ≤ ∑ i, m i from hdeg)).trans (by simpa only [pow_one] using hq)

#print axioms atlasN7Lipschitz
end Q484.Main
