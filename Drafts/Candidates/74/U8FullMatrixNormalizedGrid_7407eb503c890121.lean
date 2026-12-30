import U8BlockMaskCorrection
import JMapBridgeU8SelectedRowsNormalizedGrid

namespace Q484.Local
open scoped NumberField Classical

theorem u8FullMatrixNormalizedGrid :
open scoped NumberField Classical in
∀ {F R D W : Type} [Field F] [NumberField F] [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D] (fw : Q484.Local.fullBallApproximation F)
    (S : Finset R) (c d : ℕ) (hT : 1 ≤ S.card) (_hd : 1 ≤ d) (hd : d^2 ≤ S.card)
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (Q484.Local.greedyWidth rem blocks g))
    (hr : rem.card * d < Fintype.card R)
    (hl : ∀ B : ↥blocks, S.card ≤ B.val.card * d)
    (width : ∀ g, Q484.Local.greedyWidth rem blocks g ≤ S.card)
    (repr : ∀ g, ∃ (x : R) (emb : Fin (Q484.Local.greedyWidth rem blocks g) ↪ ↥S),
      (∀ i, x + (emb i).val = idx.symm ⟨g,i⟩) ∧
      ∀ P : R → Prop, (∀ a, (S.filter fun y => ¬ P (a+y)).card ≤ c) →
        (Finset.univ.filter fun i : Fin (Q484.Local.greedyWidth rem blocks g) => ¬ P (idx.symm ⟨g,i⟩)).card ≤ c)
    (M : W → R → Matrix D D F)
    (H : ℝ) (hh : 0 ≤ H)
    (row : ∀ r, Q484.Local.groupRankHeight (F := F) (fun z => ∃ u k l, M u r k l = z) H)
    (good : NumberField.FinitePlace F → R → Prop) (good' : NumberField.InfinitePlace F → R → Prop)
    (small : ∀ v x, (S.filter fun y => ¬ good v (x+y)).card ≤ c)
    (small' : ∀ v x, (S.filter fun y => ¬ good' v (x+y)).card ≤ c)
    (b : NumberField.FinitePlace F → ℝ) (a : NumberField.InfinitePlace F → ℝ)
    (reg : ∀ v u r, good v r → ∀ k l, max 1 (Q484.Local.groupRankAbs v (M u r k l)) ≤ (2 : ℝ) ^ b v)
    (reg' : ∀ v u r, good' v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v)
    (H₀ : ℝ) (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (total : ∀ s : Finset (NumberField.FinitePlace F),
      (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * b v) +
        (∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v) ≤ H₀),
    let N := fun u r => Sum.elim (fun _ : ↥blocks => M u r) (fun _ : ↥rem => (0 : Matrix D D F)) (idx r).1
    let T := S.card
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    let t := Q484.Local.greedyWidth rem blocks
    let bad := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ good v (idx.symm ⟨g,i⟩)
    let bad' := fun g v => Finset.univ.filter fun i : Fin (t g) => ¬ good' v (idx.symm ⟨g,i⟩)
    let raw := fun u g => Matrix.of fun i j : Fin (t g) × D =>
      if i.1 = j.1 then N u (idx.symm ⟨g,j.1⟩) i.2 j.2 else 0
    let A := fun u => Q484.Local.u8RowMatrix (N u)
    (∀ g v, (bad g v).card ≤ c) ∧ (∀ g v, (bad' g v).card ≤ c) ∧
    (∀ u, A u = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx D) (raw u)) ∧
    (∀ u (r : ↥rem), raw u (.inr r) = 0) ∧
    ∃ C : Matrix (R × D) (R × D) F, ∃ P : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx D) P ∧
      (∀ g, (1 - P g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank * d ≤ 2 * c * Fintype.card (R × D) ∧
      Q484.Local.groupRankHeight (F := F) (fun z => ∃ u i j, (A u * C) i j = z)
        (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : NumberField.FinitePlace F) u i j, Q484.Local.groupRankAbs v ((A u * C) i j) ≤
        (2 : ℝ) ^ (b v + B + c * Real.logb 2 T.factorial)) ∧
      (∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • A u) - ∑ u ∈ s, x u • (A u * C)).rank * d ≤
          2 * c * Fintype.card (R × D)) ∧
      ∀ (s : Finset W) (x : W → F),
        ((∑ u ∈ s, x u • Q484.Local.u8RowMatrix (M u)) - ∑ u ∈ s, x u • (A u * C)).rank * d ≤
          (2 * c + 1) * Fintype.card (R × D) := by
  intro F R D W _ _ _ _ _ _ _ fw S c d hT hdpos hd rem blocks idx hr hl width repr
  intro M H hh row good good' small small' b a reg reg' H₀ hb ha total N
  obtain ⟨discard, _, maskedHeight, maskedFinite, maskedArch, compareFull⟩ :=
    u8BlockMaskCorrection rem blocks idx M H row good good' b a hb ha reg reg' d hr c
  obtain ⟨badFinite, badArch, reorder, zeroRows, C, P, grid, blockLoss, loss,
      height, places, compareMasked⟩ :=
    u8SelectedRowsNormalizedGrid fw S c d hT hdpos hd rem blocks idx hr hl width repr
      N discard H hh maskedHeight good good' small small' b a maskedFinite maskedArch
      H₀ hb ha total
  intro T B t bad bad' raw A
  exact ⟨badFinite, badArch, reorder, zeroRows, C, P, grid, blockLoss, loss,
    height, places, compareMasked, compareFull C loss⟩

end Q484.Local
