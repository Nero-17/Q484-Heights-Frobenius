import U8BlockMaskInputs
import U8BlockMaskRank

namespace Q484.Local
open NumberField
open scoped NumberField Classical

theorem u8BlockMaskCorrection :
open NumberField Q484.Local in
open scoped NumberField Classical in
∀ {F R D W : Type} [Field F] [NumberField F] [AddCommGroup R] [Fintype R]
    [DecidableEq R] [Fintype D] [DecidableEq D]
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (M : W → R → Matrix D D F) (H : ℝ)
    (row : ∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, M u r k l = z) H)
    (good : FinitePlace F → R → Prop) (good' : InfinitePlace F → R → Prop)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (reg : ∀ v u r, good v r → ∀ k l, max 1 (groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ b v)
    (reg' : ∀ v u r, good' v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v)
    (d : ℕ) (hr : rem.card * d < Fintype.card R) (c : ℕ),
    let N := fun u r => Sum.elim (fun _ : ↥blocks => M u r) (fun _ : ↥rem => (0 : Matrix D D F)) (idx r).1
    let A := fun P : R → Matrix D D F => Matrix.of fun i j : R × D => if i.1 = j.1 then P j.1 i.2 j.2 else 0
    (∀ u (r : ↥rem) i, N u (idx.symm ⟨.inr r,i⟩) = 0) ∧
    (∀ u (g : ↥blocks) i, N u (idx.symm ⟨.inl g,i⟩) = M u (idx.symm ⟨.inl g,i⟩)) ∧
    (∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, N u r k l = z) H) ∧
    (∀ v u r, good v r → ∀ k l, max 1 (groupRankAbs v (N u r k l)) ≤ (2 : ℝ) ^ b v) ∧
    (∀ v u r, good' v r → ∀ k l, max 1 ‖v.embedding (N u r k l)‖ ≤ (2 : ℝ) ^ a v) ∧
    ∀ C : Matrix (R × D) (R × D) F,
      (1 - C).rank * d ≤ 2 * c * Fintype.card (R × D) →
      ∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • A (M u)) - ∑ u ∈ s, x u • (A (N u) * C)).rank * d ≤
          (2 * c + 1) * Fintype.card (R × D) := by
  intro F R D W _ _ _ _ _ _ _ rem blocks idx M H row good good' b a hb ha reg reg' d hr c N A
  obtain ⟨discard, keep, height, finite, arch⟩ :=
    u8BlockMaskInputs rem blocks idx M H row good good' b a hb ha reg reg'
  refine ⟨discard, keep, height, finite, arch, ?_⟩
  intro C hC s x
  have loss : ((∑ u ∈ s, x u • A (M u)) - ∑ u ∈ s, x u • A (N u)).rank * d ≤
      Fintype.card (R × D) := by
    refine (Nat.mul_le_mul_right d (u8BlockMaskRank rem blocks idx M s x)).trans ?_
    rw [Fintype.card_prod, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ hr.le
  have expand : (∑ u ∈ s, x u • A (M u)) - ∑ u ∈ s, x u • (A (N u) * C) =
      ((∑ u ∈ s, x u • A (M u)) - ∑ u ∈ s, x u • A (N u)) +
        (∑ u ∈ s, x u • A (N u)) * (1 - C) := by
    rw [mul_sub, mul_one, Finset.sum_mul]
    simp only [smul_mul_assoc]
    abel
  rw [expand]
  refine (Nat.mul_le_mul_right d (Q484.Tensor.rankSumBound _ _)).trans ?_
  rw [Nat.add_mul, Nat.add_mul (2*c) 1, one_mul, Nat.add_comm (2*c*_)]
  exact Nat.add_le_add loss ((Nat.mul_le_mul_right d (Matrix.rank_mul_le_right _ _)).trans hC)

end Q484.Local
