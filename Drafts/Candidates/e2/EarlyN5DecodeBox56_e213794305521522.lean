import Q484.Corners.BoxReorder
import Q484.Corners.Cross
import Q484.Smooth.BlockFlatten

namespace Q484.Compression

theorem earlyN5DecodeBox56 {Ξ P W Register Shift : Type}
    [DecidableEq P] [DecidableEq W] [Fintype W] {N k count : ℕ} [NeZero N]
    (origin : W → Fin k → ℤ)
    (tag : Register × Shift → Ξ)
    (index : Fin count → Register × Shift → Fin k)
    (r : Fin count → Register × Shift → ℕ)
    (z : Fin count → Register × Shift → ℤ) :
    let u := fun j a => (2 : ℤ) ^ r j a * z j a
    let f := fun j a (t : Fin k) => if t = index j a then u j a else 0
    let F := fun (b : Bool) j a => Q484.Corners.boxRegister P
      (if b then Q484.Smooth.blockShiftLetter N W (f j a)
       else Q484.Corners.globalMatrix N origin (-(f j a)) 1)
    ((∃ decode : Ξ → Fin k → ℤ, ∀ j a t, decode (tag a) t = f j a t) ↔
      ∀ j a i c, tag a = tag c →
        u j a = u i c ∧ (u j a = 0 ∨ index j a = index i c)) ∧
    ((∃ decode : Ξ → Fin k → ℤ, ∀ j a t, decode (tag a) t = f j a t) →
      ∀ j₀ : Fin count, ∀ b j a, F b j a = F b j₀ a) := by
  classical
  intro u f F
  constructor
  · constructor
    · rintro ⟨decode, hd⟩ j a i c he
      have h (t : Fin k) : f j a t = f i c t :=
        (hd j a t).symm.trans ((congrArg (fun x => decode x t) he).trans (hd i c t))
      by_cases hij : index j a = index i c
      · exact ⟨by simpa [f, hij] using h (index i c), Or.inr hij⟩
      · have hz : u j a = 0 := by simpa [f, hij] using h (index j a)
        have hw : 0 = u i c := by simpa [f, Ne.symm hij] using h (index i c)
        exact ⟨hz.trans hw, Or.inl hz⟩
    · intro h
      let decode := fun x : Ξ =>
        if hx : ∃ p : Fin count × (Register × Shift), tag p.2 = x then
          f hx.choose.1 hx.choose.2 else 0
      refine ⟨decode, ?_⟩
      intro j a t
      have hx : ∃ p : Fin count × (Register × Shift), tag p.2 = tag a :=
        ⟨(j,a), rfl⟩
      have hd : decode (tag a) = f hx.choose.1 hx.choose.2 := dif_pos hx
      obtain ⟨hu, hi⟩ := h hx.choose.1 hx.choose.2 j a hx.choose_spec
      rw [hd]
      rcases hi with hz | hi
      · have hw : u j a = 0 := hu.symm.trans hz
        simp [f, hz, hw]
      · simp only [f, hu, hi]
  · rintro ⟨decode, hd⟩ j₀ b j a
    have same : f j a = f j₀ a := funext fun t => (hd j a t).symm.trans (hd j₀ a t)
    dsimp only [F]
    rw [same]

end Q484.Compression
