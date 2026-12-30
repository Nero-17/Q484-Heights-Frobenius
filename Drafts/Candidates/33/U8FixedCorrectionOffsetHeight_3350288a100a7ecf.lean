import U8TwoGridJointBudget
import AtlasN9OffsetDiscardJoint
namespace Q484.Local
open scoped NumberField

set_option maxHeartbeats 1500000
theorem u8FixedCorrectionOffsetHeight : (open scoped NumberField in
∀ {F R D W V E : Type} [Field F] [NumberField F]
    [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    {n N : ℕ} [NeZero N]
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × D)
    (ρ₀ : E) (v₀ : V) (offset : V → E → Fin n → ZMod N)
    (M : W → R → Matrix D D F) (C : Matrix (R × D) (R × D) F)
    (pole unused : Q484.Readout.FullGrid (Fin n) N → Prop)
    (hz : ∀ u i, pole i ∨ unused i → ∀ j, Q484.Local.u8RowMatrix (M u) (e i) (e j) = 0)
    (H : ℝ) (bound : NumberField.FinitePlace F → ℝ)
    (height : Q484.Local.groupRankHeight (F := F)
      (fun z => ∃ u i j, (Q484.Local.u8RowMatrix (M u) * C) i j = z) H)
    (finite : ∀ w u i j, Q484.Local.groupRankAbs w ((Q484.Local.u8RowMatrix (M u) * C) i j) ≤
      (2 : ℝ) ^ bound w),
    let π := fun v => (Q484.Mixed.markGrid (offset v ρ₀)).toEquiv
    let rows := fun u => (Q484.Local.u8RowMatrix (M u)).submatrix e e
    let corrected := fun v u => Q484.Local.waveShear (π v) (rows u) *
      Q484.Local.waveShear (π v) (C.submatrix e e)
    let original := fun z : F => ∃ u i j, (Q484.Local.u8RowMatrix (M u) * C) i j = z
    let joint := fun z : F => ∃ v u i j, corrected v u i j = z
    (∀ v u i j, corrected v u i j =
      (Q484.Local.u8RowMatrix (M u) * C) (e (π v i)) (e (π v j))) ∧
    (∀ v u i, pole (π v i) ∨ unused (π v i) → ∀ j, corrected v u i j = 0) ∧
    (∀ v u i j, corrected v u i j =
      corrected v₀ u ((π v₀).symm (π v i)) ((π v₀).symm (π v j))) ∧
    joint = original ∧
    (∀ B : ℝ, Q484.Local.groupRankHeight (F := F) joint B ↔
      Q484.Local.groupRankHeight (F := F) original B) ∧
    Q484.Local.groupRankHeight (F := F) joint H ∧
    ∀ w z, joint z → Q484.Local.groupRankAbs w z ≤ (2 : ℝ) ^ bound w) := by
  intro F R D W V E field nf fr dr fd dd n N nz e ρ₀ v₀ offset M C pole unused hz H bound height finite π rows corrected original joint
  have entry : ∀ v u i j, corrected v u i j =
      (u8RowMatrix (M u) * C) (e (π v i)) (e (π v j)) := by
    intro v u i j
    dsimp only [corrected, rows]
    rw [waveShear_mul, Matrix.submatrix_mul_equiv]
    rfl
  have hsame : joint = original := by
    funext z
    apply propext
    constructor
    · rintro ⟨v, u, i, j, rfl⟩
      exact ⟨u, e (π v i), e (π v j), (entry v u i j).symm⟩
    · rintro ⟨u, i, j, rfl⟩
      refine ⟨v₀, u, (π v₀).symm (e.symm i), (π v₀).symm (e.symm j), ?_⟩
      rw [entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hoff := atlasN9OffsetDiscardJoint ρ₀ v₀ offset pole unused rows (C.submatrix e e) hz
  refine ⟨entry, hoff.1, hoff.2.2, hsame, ?_, ?_, ?_⟩
  · intro B
    rw [hsame]
  · rw [hsame]
    exact height
  · intro w z h
    rw [hsame] at h
    obtain ⟨u, i, j, rfl⟩ := h
    exact finite w u i j

end Q484.Local
