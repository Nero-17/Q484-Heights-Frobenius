import EarlyN5MaskCenter127

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskResidual129 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {Y H : Type} [Fintype Y] (old new : Ξ)
    (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (M : H → Matrix Y Y ℂ)
    (h' h₀ : H) (R r₁ : ℕ) (hR : 0 < R)
    (hr : R^18 * (V * M h₀ * A - u.U₀ new).rank ≤ Fintype.card X)
    (hZ : (u.data.1 old - V * M h' * A).rank ≤ r₁) :
    letI := u.finΛ
    letI := u.decΛ
    let E := V * (M h' - M h₀) * A
    ∃ L : Matrix X X ℂ, u.data.1 old = u.data.1 new + L + E ∧
      L.rank ≤ r₁ + Fintype.card X / R^18 ∧
      (u.R * L * u.C).rank ≤ r₁ + Fintype.card X / R^18 ∧
      (h' = h₀ → E = 0) := by
  letI := u.finΛ
  letI := u.decΛ
  intro E
  have hc : (V * M h₀ * A - u.data.1 new).rank ≤ Fintype.card X / R^18 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hR 18)).mpr
    rw [Nat.mul_comm]
    exact hr
  let L := (u.data.1 old - V * M h' * A) + (V * M h₀ * A - u.data.1 new)
  have hL : L.rank ≤ r₁ + Fintype.card X / R^18 :=
    (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add hZ hc)
  refine ⟨L, ?_, hL, (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans hL), ?_⟩
  · unfold L E
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  · intro he
    simp [E, he]

end Q484.Compression.BoxInputs
