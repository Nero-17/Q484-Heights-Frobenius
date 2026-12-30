import Q484.Compression.AssembleBox
import Q484.Corners.PhysicalShift

namespace Q484.Compression.BoxInputs
open Q484.Corners Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5PhysicalCenter125 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    (g : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    {Λ₀ W₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    (old new : Ξ) (b : Fin k → ℤ) (hl : g.letter new = .inl b)
    (hid : u.data.1 new = g.U₀ new)
    (b₀ : (Λ₀ × W₀) ≃ ((↥full → g.Λ) × W)) (origin : W₀ → Fin k → ℤ)
    (disjoint : Function.Injective (boxPosition (N := N) origin)) (loss : ℕ) :
    letI := u.finΛ
    letI := u.decΛ
    letI := g.finΛ
    letI := g.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b₀
    let T := RetainedBox full m J
    let Y := T × Λ₀ × W₀ × (Fin k → Fin N)
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (L B : Matrix Y Y ℂ),
    g.C.submatrix id e = V * L → g.R.submatrix e id = B * A →
    L * B = 1 →
    (∀ Z : Matrix (W₀ × (Fin k → Fin N)) (W₀ × (Fin k → Fin N)) ℂ,
      (∀ i j, Z i j ≠ 0 → i.1 = j.1) →
      B * registerShift T (registerShift Λ₀ Z) * L = registerShift T (registerShift Λ₀ Z)) →
    let center := V * registerShift T (registerShift Λ₀ (globalMatrix N origin (-b) 1)) * A
    (u.data.1 old - center).rank * N + Fintype.card X * (∑ r, (b r).natAbs) ≤ loss * N →
    ∃ P rect : Matrix (((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N))
      (((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ,
      u.R * u.data.1 old * u.C - u.R * u.data.1 new * u.C = P + rect ∧
      (P.rank + rect.rank) * N ≤ loss * N := by
  letI := u.finΛ
  letI := u.decΛ
  letI := g.finΛ
  letI := g.decΛ
  intro e T Y V A L B hL hB hLB hs center hbudget
  have hc : (center - g.U₀ new).rank * N ≤ Fintype.card X * ∑ r, (b r).natAbs :=
    physicalShift_rank g new b hl b₀ origin disjoint V A L B hL hB hLB hs
  have contract (M : Matrix X X ℂ) : (u.R * M * u.C).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine ⟨u.R * (u.data.1 old - center) * u.C, u.R * (center - g.U₀ new) * u.C, ?_, ?_⟩
  · rw [hid, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    abel
  · rw [Nat.add_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul_right N (contract _))
      ((Nat.mul_le_mul_right N (contract _)).trans hc)).trans hbudget

end Q484.Compression.BoxInputs
