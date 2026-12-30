import Q484.SignedFull.PhysicalStationRank

open Filter Asymptotics Q484.Scales Q484.TraceNext

theorem Q484.TraceNext.n4PhysicalMinimumWidth :
open Filter Asymptotics Q484.Scales Q484.TraceNext in
∀ {M D : ℕ → ℕ} (h : PaperScale M D) (k : ℕ) (initial : ℕ → ℝ),
  (∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (M i) : ℝ)^(-c))) →
  ∀ᶠ i in atTop, ∀ {H b N : ℕ}, 0 < H → 0 < N →
    ⌊((H*N^b : ℕ) : ℝ) / stationWeight (smoothR (M i)) (initial i)⌋₊ ≤
      ⌊((N^b : ℕ) : ℝ) * H * ((auxU k (M i) : ℝ)^500)⁻¹⌋₊ := by
  intro M D h k initial hi
  filter_upwards [physicalStationRank h k initial hi] with i hr
  intro H b N hH hN
  have hp : 0 < N ^ b := pow_pos hN b
  have hh := hr (H := H) (ca := N ^ b) (ci := 1) (b := b) (N := N)
    (ρ := ⌊((H*N^b : ℕ) : ℝ) / stationWeight (smoothR (M i)) (initial i)⌋₊)
    hH hp Nat.one_pos (by rw [mul_one]) le_rfl
  rw [Nat.cast_one, mul_one] at hh
  apply Nat.le_floor
  rw [mul_comm (((N^b : ℕ) : ℝ) * H)]
  exact (div_le_iff₀ (by positivity : 0 < ((N^b : ℕ) : ℝ) * H)).mp hh
