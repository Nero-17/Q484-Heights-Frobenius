import Q484.Local.GroupRankNormalized
import Q484.Local.GreedyIndex

namespace Q484.Local
open NumberField
open scoped NumberField Classical

theorem u8BlockMaskInputs :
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
    (reg' : ∀ v u r, good' v r → ∀ k l, max 1 ‖v.embedding (M u r k l)‖ ≤ (2 : ℝ) ^ a v),
    let N := fun u r => Sum.elim (fun _ : ↥blocks => M u r) (fun _ : ↥rem => (0 : Matrix D D F)) (idx r).1
    (∀ u (r : ↥rem) i, N u (idx.symm ⟨.inr r,i⟩) = 0) ∧
    (∀ u (g : ↥blocks) i, N u (idx.symm ⟨.inl g,i⟩) = M u (idx.symm ⟨.inl g,i⟩)) ∧
    (∀ r, groupRankHeight (F := F) (fun z => ∃ u k l, N u r k l = z) H) ∧
    (∀ v u r, good v r → ∀ k l, max 1 (groupRankAbs v (N u r k l)) ≤ (2 : ℝ) ^ b v) ∧
    (∀ v u r, good' v r → ∀ k l, max 1 ‖v.embedding (N u r k l)‖ ≤ (2 : ℝ) ^ a v) := by
  intro F R D W _ _ _ _ _ _ _ rem blocks idx M H row good good' b a hb ha reg reg'
  intro N
  have entry (u : W) (r : R) (k l : D) :
      N u r k l = 0 ∨ N u r k l = M u r k l := by
    unfold N
    cases (idx r).1 <;> simp
  have hz (v : FinitePlace F) : groupRankAbs v (0 : F) = 0 := by
    rw [groupRankAbs, map_zero, Real.zero_rpow (inv_pos.mpr (groupRankDegree_pos v)).ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u r i
    simp [N]
  · intro u g i
    simp [N]
  · intro r
    obtain ⟨f, e, hf, he, hfin, hinf, cost⟩ := row r
    refine ⟨f, e, hf, he, ?_, ?_, cost⟩
    · rintro v _ ⟨u,k,l,rfl⟩
      rcases entry u r k l with h | h
      · rw [h, hz]
        positivity
      · exact hfin v _ ⟨u,k,l,h.symm⟩
    · rintro v _ ⟨u,k,l,rfl⟩
      rcases entry u r k l with h | h
      · rw [h, map_zero, norm_zero]
        positivity
      · exact hinf v _ ⟨u,k,l,h.symm⟩
  · intro v u r hgood k l
    rcases entry u r k l with h | h
    · rw [h, hz, max_eq_left zero_le_one]
      exact Real.one_le_rpow (by norm_num) (hb v)
    · rw [h]
      exact reg v u r hgood k l
  · intro v u r hgood k l
    rcases entry u r k l with h | h
    · rw [h, map_zero, norm_zero, max_eq_left zero_le_one]
      exact Real.one_le_rpow (by norm_num) (ha v)
    · rw [h]
      exact reg' v u r hgood k l

end Q484.Local
