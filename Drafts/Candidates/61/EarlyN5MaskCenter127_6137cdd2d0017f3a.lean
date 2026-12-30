import EarlyN5FiniteLeg110

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskCenter127 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {Y : Type} [Fintype Y] (old new : Ξ)
    (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (M : Matrix Y Y ℂ)
    (R loss : ℕ) (hR : 0 < R)
    (hr : R^18 * (V * M * A - u.U₀ new).rank ≤ Fintype.card X)
    (hb : (u.data.1 old - V * M * A).rank + Fintype.card X / R^18 ≤ loss) :
    letI := u.finΛ
    letI := u.decΛ
    ∃ P rect : Matrix (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
          (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
          u.R * u.data.1 (old) * u.C - u.R * u.data.1 (new) * u.C = P + rect ∧
          (P.rank + rect.rank) * N ≤ loss * N := by
  letI := u.finΛ
  letI := u.decΛ
  have hc : (V * M * A - u.data.1 new).rank ≤ Fintype.card X / R^18 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hR 18)).mpr
    rw [Nat.mul_comm]
    exact hr
  have contract (Z : Matrix X X ℂ) : (u.R * Z * u.C).rank ≤ Z.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine ⟨u.R * (u.data.1 old - V * M * A) * u.C,
    u.R * (V * M * A - u.data.1 new) * u.C, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    abel
  · exact Nat.mul_le_mul_right N ((Nat.add_le_add (contract _)
      ((contract _).trans hc)).trans hb)

end Q484.Compression.BoxInputs
