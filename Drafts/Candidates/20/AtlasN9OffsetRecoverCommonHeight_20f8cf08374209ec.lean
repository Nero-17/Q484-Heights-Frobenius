import Q484.MixedFull.MarkGrid
import Q484.Local.WaveShear
import Q484.Local.GroupRankNormalized
namespace Q484.Local

theorem atlasN9OffsetRecoverCommonHeight : ∀ {n N : ℕ} [NeZero N] {L S V R : Type} [Field L] [NumberField L]
    (ρ₀ : R) (d : V → R → Fin n → ZMod N)
    (M : S → Matrix (Q484.Readout.FullGrid (Fin n) N) (Q484.Readout.FullGrid (Fin n) N) L)
    (C : Matrix (Q484.Readout.FullGrid (Fin n) N) (Q484.Readout.FullGrid (Fin n) N) L)
    (H : ℝ) (bound : NumberField.FinitePlace L → ℝ)
    (hheight : Q484.Local.groupRankHeight (F := L)
      (fun z => ∃ τ : Equiv.Perm (Q484.Readout.FullGrid (Fin n) N), ∃ s i j,
        (Q484.Local.waveShear τ (M s) * Q484.Local.waveShear τ C) i j = z) H)
    (hfinite : ∀ (τ : Equiv.Perm (Q484.Readout.FullGrid (Fin n) N))
      (w : NumberField.FinitePlace L) s i j,
      Q484.Local.groupRankAbs w ((Q484.Local.waveShear τ (M s) * Q484.Local.waveShear τ C) i j) ≤ bound w),
    let π := fun v => (Q484.Mixed.markGrid (d v ρ₀)).toEquiv
    let joint := fun z : L => (∃ s i j, (M s * C) i j = z) ∨
      (∃ v s i j, (Q484.Local.waveShear (π v) (M s) * Q484.Local.waveShear (π v) C) i j = z)
    Q484.Local.groupRankHeight (F := L) (fun z => ∃ s i j, (M s * C) i j = z) H ∧
      Q484.Local.groupRankHeight (F := L) joint H ∧
      ∀ (w : NumberField.FinitePlace L) z, joint z → Q484.Local.groupRankAbs w z ≤ bound w := by
  intro n N inst L S V R field nf ρ₀ d M C H bound hheight hfinite π joint
  have base : ∀ s i j,
      (waveShear (Equiv.refl _) (M s) * waveShear (Equiv.refl _) C) i j =
        (M s * C) i j := by
    intro s i j
    rw [waveShear_mul]
    rfl
  have transport : ∀ z, joint z →
      ∃ τ : Equiv.Perm (Q484.Readout.FullGrid (Fin n) N), ∃ s i j,
        (waveShear τ (M s) * waveShear τ C) i j = z := by
    rintro z (⟨s, i, j, rfl⟩ | ⟨v, s, i, j, rfl⟩)
    · exact ⟨Equiv.refl _, s, i, j, base s i j⟩
    · exact ⟨π v, s, i, j, rfl⟩
  obtain ⟨f, a, hf, ha, hfin, hinf, hcost⟩ := hheight
  refine ⟨⟨f, a, hf, ha, ?_, ?_, hcost⟩, ⟨f, a, hf, ha, ?_, ?_, hcost⟩, ?_⟩
  · exact fun w z hz => hfin w z (transport z (Or.inl hz))
  · exact fun w z hz => hinf w z (transport z (Or.inl hz))
  · exact fun w z hz => hfin w z (transport z hz)
  · exact fun w z hz => hinf w z (transport z hz)
  · intro w z hz
    obtain ⟨τ, s, i, j, rfl⟩ := transport z hz
    exact hfinite τ w s i j

end Q484.Local
