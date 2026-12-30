import Mathlib

open Filter

namespace Q484.JN4Arch

theorem geometric_precision {C r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, C * r ^ n < ε := by
  have h : Tendsto (fun n : ℕ => C * r ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
  exact h.eventually (gt_mem_nhds hε)

theorem uniform_precision {ι : Type*} (places : Finset ι)
    (C r ε : ι → ℝ) (hr : ∀ v ∈ places, 0 ≤ r v ∧ r v < 1)
    (hε : ∀ v ∈ places, 0 < ε v) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ places, C v * r v ^ n < ε v := by
  classical
  induction places using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N, hN⟩ := ih (fun v hv => hr v (Finset.mem_insert_of_mem hv))
      (fun v hv => hε v (Finset.mem_insert_of_mem hv))
    obtain ⟨M, hM⟩ := eventually_atTop.1 (geometric_precision (C := C a)
      (hr a (by simp)).1 (hr a (by simp)).2 (hε a (by simp)))
    refine ⟨max N M, fun n hn v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact hM n (le_trans (le_max_right _ _) hn)
    · exact hN n (le_trans (le_max_left _ _) hn) v h

theorem compressed_error {ι : Type*} (places : Finset ι)
    (C r : ι → ℝ) (error : ι → ℕ → ℝ) (P : ℝ)
    (hr : ∀ v ∈ places, 0 ≤ r v ∧ r v < 1)
    (bound : ∀ v ∈ places, ∀ n, error v n ≤ C v * r v ^ n) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ places, error v n ≤ (2 : ℝ) ^ (-P) := by
  obtain ⟨N, hN⟩ := uniform_precision places C r (fun _ => (2 : ℝ) ^ (-P))
    hr (fun _ _ => by positivity)
  exact ⟨N, fun n hn v hv => (bound v hv n).trans (hN n hn v hv).le⟩

end Q484.JN4Arch
