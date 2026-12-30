import Mathlib

open Filter Topology

namespace Q484

theorem n22QPowerCongruence {K : Type*} [NormedField K]
    (t : Fin 5 → K) (p : K) (q a : ℕ)
    (ht : ∀ i, ‖t i‖ < 1) (hp : 0 < ‖p‖) (hq : 2 ≤ q) :
    ∀ᶠ m : ℕ in atTop, ∀ i : Fin 5,
      ‖t i ^ (q ^ m)‖ ≤ ‖p‖ ^ a ∧ ‖t i ^ (q ^ m) / p ^ a‖ ≤ 1 := by
  have hpow : Tendsto (fun m : ℕ => q ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (show 1 < q by omega)
  apply eventually_all.mpr
  intro i
  have hlim : Tendsto (fun m : ℕ => ‖t i‖ ^ (q ^ m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (ht i)).comp hpow
  have hpos : 0 < ‖p‖ ^ a := pow_pos hp _
  filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with m hm
  have hle : ‖t i ^ (q ^ m)‖ ≤ ‖p‖ ^ a := by
    rw [norm_pow]
    exact le_of_lt hm
  refine ⟨hle, ?_⟩
  rw [norm_div, norm_pow p, div_le_iff₀ hpos, one_mul]
  exact hle

end Q484
