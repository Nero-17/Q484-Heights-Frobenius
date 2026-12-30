import Q484.Corners.JetShift_outer
import Q484.Corners.PhysicalShift

namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5JetPhysicalCopy58 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (g : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    {α β G Y P : Type} [Fintype α] [Fintype β] [Fintype G] [Fintype Y] [Fintype P]
    [DecidableEq α] [DecidableEq β] [DecidableEq G] [DecidableEq Y] [DecidableEq P]
    {d J₀ : ℕ} (qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ r, Function.Bijective (qG r)) (e : Fin k ≃ α × β × Fin d)
    (l : Ξ) (b : Fin k → ℤ) (hl : g.letter l = .inl b)
    (b₀ : (Y × (α × β → JetIndex d J₀)) ≃ ((↥full → g.Λ) × W)) :
    letI := g.finΛ
    letI := g.decΛ
    let T := RetainedBox full m J
    let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv qG hqG e J₀)
    let ρ := reorderEquiv T (Fin k → Fin N) b₀
    let S := T × Y × (α × β → JetIndex d J₀) × (Fin k → Fin N)
    ∀ (U : Matrix X (T × Y × (α × β → JetIndex d J₀ × G)) ℂ)
      (R : Matrix (T × Y × (α × β → JetIndex d J₀ × G)) X ℂ)
      (L B : Matrix S S ℂ),
    g.C.submatrix id ρ = U.submatrix id (Prod.map id E) * L →
    g.R.submatrix ρ id = B * R.submatrix (Prod.map id E) id →
    L * B = 1 →
    (∀ Z : Matrix ((α × β → JetIndex d J₀) × (Fin k → Fin N))
        ((α × β → JetIndex d J₀) × (Fin k → Fin N)) ℂ,
      (∀ i j, Z i j ≠ 0 → i.1 = j.1) →
      B * registerShift T (registerShift Y Z) * L = registerShift T (registerShift Y Z)) →
    let physical := U * registerShift T (registerShift Y (jetShift qG e J₀ b)) * R
    (physical - g.U₀ l).rank * N ≤ Fintype.card X * ∑ i, (b i).natAbs ∧
    (registerShift P physical - registerShift P (g.U₀ l)).rank ≤
      Fintype.card P * (Fintype.card X * ∑ i, (b i).natAbs) / N := by
  letI := g.finΛ
  letI := g.decΛ
  intro T E ρ S U R L B hL hB hLB hs physical
  have hr : (physical - g.U₀ l).rank * N ≤ Fintype.card X * ∑ i, (b i).natAbs := by
    unfold physical
    rw [jetShift_outer_eq qG hqG e J₀ U R b]
    exact physicalShift_rank g l b hl b₀ (jetOrigin (J := J₀) N e)
      (jetBox_injective (N := N) (J := J₀) e)
      (U.submatrix id (Prod.map id E)) (R.submatrix (Prod.map id E) id)
      L B hL hB hLB hs
  refine ⟨hr, (Nat.le_div_iff_mul_le (NeZero.pos N)).mpr ?_⟩
  refine (Nat.mul_le_mul_right N (registerShift_rank_sub P physical (g.U₀ l))).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hr

end Q484.Corners
