import U8FixedCorrectionOffsetHeight
import AtlasN9OffsetTaylorFW
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 2000000
open Q484.Arch MvPolynomial
theorem u8PoleTaylorCoefficientRows : (open Q484.Local Q484.Arch MvPolynomial in open scoped Classical in
∀ {F K R W T : Type} [Field F] [NormedField K] [DecidableEq R]
    {n N d : ℕ} [NeZero N] (S : Finset (Fin d → ℕ))
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × ↥S)
    (π : Equiv.Perm (Q484.Readout.FullGrid (Fin n) N))
    (pole unused : R → Prop)
    (a : W → R → (Fin d → ℕ) → K)
    (b : W → R → (Fin d → ℕ) → MvPolynomial T F),
    let raw := fun w r k => if pole r then 0 else b w r k
    let M := fun w (m : T →₀ ℕ) r => Matrix.of fun i j : ↥S =>
      if j.val ≤ i.val then (raw w r (i.val - j.val)).coeff m else 0
    let star := fun w => waveShear π ((localGridJet S (fun r k =>
      if pole r ∨ unused r then 0 else a w r k)).submatrix e e)
    let tay := fun w => waveShear π ((polyGridJet S (fun r k =>
      if unused r then 0 else raw w r k)).submatrix e e)
    (∀ w m i, pole (e i).1 → ∀ l, M w m (e i).1 (e i).2 l = 0) ∧
    (∀ w m i j, (tay w i j).coeff m =
      u8RowMatrix (fun r => if unused r then 0 else M w m r) (e (π i)) (e (π j))) ∧
    (∀ w i, pole (e (π i)).1 ∨ unused (e (π i)).1 →
      ∀ j, star w i j = 0 ∧ tay w i j = 0) ∧
    ∀ w i, ¬pole (e (π i)).1 → ¬unused (e (π i)).1 → ∀ j,
      star w i j = localGridJet S (a w) (e (π i)) (e (π j)) ∧
      tay w i j = polyGridJet S (b w) (e (π i)) (e (π j))) := by
  intro F K R W T _ _ _ n N d _ S e π pole unused a b raw M star tay
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w m i hi l
    simp [M, raw, hi]
  · intro w m i j
    by_cases h : (e (π i)).1 = (e (π j)).1
    · by_cases hu : unused (e (π j)).1
      · simp [tay, waveShear, polyGridJet, u8RowMatrix, h, hu]
      · by_cases hk : (e (π j)).2.val ≤ (e (π i)).2.val
        · simp [tay, waveShear, polyGridJet, u8RowMatrix, h, hu, M, hk]
        · simp [tay, waveShear, polyGridJet, u8RowMatrix, h, hu, M, hk]
    · simp [tay, waveShear, polyGridJet, u8RowMatrix, h]
  · intro w i hi j
    by_cases h : (e (π i)).1 = (e (π j)).1
    · rw [h] at hi
      rcases hi with hp | hu
      · simp [star, tay, waveShear, localGridJet, polyGridJet, h, raw, hp]
      · simp [star, tay, waveShear, localGridJet, polyGridJet, h, raw, hu]
    · simp [star, tay, waveShear, localGridJet, polyGridJet, h]
  · intro w i hp hu j
    by_cases h : (e (π i)).1 = (e (π j)).1
    · rw [h] at hp hu
      simp [star, tay, waveShear, localGridJet, polyGridJet, h, raw, hp, hu]
    · simp [star, tay, waveShear, localGridJet, polyGridJet, h]
end Q484.Local
