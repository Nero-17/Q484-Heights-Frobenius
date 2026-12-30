import Q484.MixedFull.MarkGrid
import Q484.Local.WaveShear
namespace Q484.Local

theorem atlasN9OffsetDiscardJoint : ∀ {n N : ℕ} [NeZero N] {L S V R : Type} [Field L]
    (ρ₀ : R) (v₀ : V) (d : V → R → Fin n → ZMod N)
    (pole unused : Q484.Readout.FullGrid (Fin n) N → Prop)
    (M : S → Matrix (Q484.Readout.FullGrid (Fin n) N) (Q484.Readout.FullGrid (Fin n) N) L)
    (C : Matrix (Q484.Readout.FullGrid (Fin n) N) (Q484.Readout.FullGrid (Fin n) N) L)
    (hz : ∀ s i, pole i ∨ unused i → ∀ j, M s i j = 0),
    let π := fun v => (Q484.Mixed.markGrid (d v ρ₀)).toEquiv
    let D := fun v s => Q484.Local.waveShear (π v) (M s) * Q484.Local.waveShear (π v) C
    (∀ v s i, pole (π v i) ∨ unused (π v i) → ∀ j, D v s i j = 0) ∧
    {z : L | ∃ v s i j, D v s i j = z} =
      {z : L | ∃ s i j, (M s * C) i j = z} ∧
    (∀ v s i j, D v s i j = D v₀ s ((π v₀).symm (π v i)) ((π v₀).symm (π v j))) := by
  intro n N inst L S V R field ρ₀ v₀ d pole unused M C hz π D
  have entry : ∀ v s i j, D v s i j = (M s * C) (π v i) (π v j) := by
    intro v s i j
    dsimp only [D]
    rw [waveShear_mul]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v s i hi j
    rw [entry, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hz s (π v i) hi k, zero_mul]
  · ext z
    constructor
    · rintro ⟨v, s, i, j, rfl⟩
      exact ⟨s, π v i, π v j, (entry v s i j).symm⟩
    · rintro ⟨s, i, j, rfl⟩
      refine ⟨v₀, s, (π v₀).symm i, (π v₀).symm j, ?_⟩
      rw [entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro v s i j
    rw [entry, entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Q484.Local
