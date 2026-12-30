import Q484.Smooth.BlockFlatten

namespace Q484.Compression

theorem earlyN5SharedShift54 {W Register Shift Ξ : Type} [DecidableEq W]
    {count k N : ℕ} [NeZero N]
    (tag : Fin count → Register × Shift → Ξ)
    (freq : Fin count → Register × Shift → Fin k → ℤ)
    (physical : (Fin k → ℤ) → Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ) :
    (∃ F : Bool → Ξ → Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ,
      ∀ j a, F false (tag j a) = physical (freq j a) ∧
        F true (tag j a) = Q484.Smooth.blockShiftLetter N W (freq j a)) ↔
    ∀ j a i b, tag j a = tag i b →
      physical (freq j a) = physical (freq i b) ∧
      Q484.Smooth.blockShiftLetter N W (freq j a) =
        Q484.Smooth.blockShiftLetter N W (freq i b) := by
  classical
  constructor
  · rintro ⟨F,h⟩ j a i b he
    exact ⟨(h j a).1.symm.trans ((congrArg (F false) he).trans (h i b).1),
      (h j a).2.symm.trans ((congrArg (F true) he).trans (h i b).2)⟩
  · intro h
    let select := fun x : Ξ =>
      if hx : ∃ p : Fin count × (Register × Shift), tag p.1 p.2 = x then
        freq hx.choose.1 hx.choose.2 else 0
    refine ⟨fun b x => if b then Q484.Smooth.blockShiftLetter N W (select x)
      else physical (select x), ?_⟩
    intro j a
    have hx : ∃ p : Fin count × (Register × Shift), tag p.1 p.2 = tag j a :=
      ⟨(j,a), rfl⟩
    have hs : select (tag j a) = freq hx.choose.1 hx.choose.2 := dif_pos hx
    simpa only [Bool.false_eq_true, if_false, if_true, hs] using
      (h hx.choose.1 hx.choose.2 j a hx.choose_spec)

end Q484.Compression
