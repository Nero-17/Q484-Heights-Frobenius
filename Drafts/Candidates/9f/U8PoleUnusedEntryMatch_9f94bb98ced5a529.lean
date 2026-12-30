import U8PoleTaylorCoefficientRows
import U8UnusedGridPoleRows
namespace Q484.Local
open Q484.Arch MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000 in
theorem u8PoleUnusedEntryMatch : (open Q484.Local Q484.Arch MvPolynomial in open scoped Classical in
∀ {F R W T V : Type} [Field F] [Fintype R] [DecidableEq R]
    {n N d : ℕ} [NeZero N] (S : Finset (Fin d → ℕ))
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × ↥S)
    (π : Equiv.Perm (Q484.Readout.FullGrid (Fin n) N))
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (pole : V → R → Prop)
    (b : W → R → (Fin d → ℕ) → MvPolynomial T F),
    let E := π.trans e
    let unusedRow := fun r => ∃ z : ↥rem, (idx r).1 = Sum.inr z
    let unused := Finset.univ.image (fun z : ↥rem × ↥S =>
      E.symm (idx.symm ⟨.inr z.1, (0 : Fin 1)⟩, z.2))
    let poles := fun v => Finset.univ.filter fun i => pole v (E i).1
    let M := fun (u : W × (T →₀ ℕ)) r => Matrix.of fun i j : ↥S =>
      if j.val ≤ i.val then (b u.1 r (i.val - j.val)).coeff u.2 else 0
    let Z := fun v (u : W × (T →₀ ℕ)) => Matrix.of fun i j =>
      (waveShear π ((polyGridJet S (fun r k =>
        if unusedRow r then 0 else if pole v r then 0 else b u.1 r k)).submatrix e e) i j).coeff u.2
    ∀ v u i, i ∉ poles v ∪ unused → ∀ j, Z v u i j = u8RowMatrix (M u) (E i) (E j)) := by
  intro F R W T V _ _ _ n N d _ S e π rem blocks idx pole b
  intro E unusedRow unused poles M Z v u i hi j
  have off : i ∉ poles v ∧ i ∉ unused := by simpa only [Finset.mem_union, not_or] using hi
  have hp : ¬ pole v (E i).1 := fun h =>
    off.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hu : ¬ unusedRow (E i).1 := by
    obtain ⟨_, tag, _, _⟩ := u8UnusedGridPoleRows E rem blocks idx M
      (fun _ => False) (by intro _ _ h; exact False.elim h)
    exact fun h => off.2 ((tag i).mpr h)
  obtain ⟨_, _, _, good⟩ := u8PoleTaylorCoefficientRows S e π (pole v) unusedRow
    (fun (_ : W) (_ : R) (_ : Fin d → ℕ) => (0 : ℂ)) b
  have he := congrArg (fun P : MvPolynomial T F => P.coeff u.2) (good u.1 i hp hu j).2
  trans (polyGridJet S (b u.1) (e (π i)) (e (π j))).coeff u.2
  · change ¬ pole v (e (π i)).1 at hp
    change ¬ unusedRow (e (π i)).1 at hu
    by_cases hrow : (e (π i)).1 = (e (π j)).1
    · have hp' : ¬ pole v (e (π j)).1 := hrow ▸ hp
      have hu' : ¬ unusedRow (e (π j)).1 := hrow ▸ hu
      simpa [Z, waveShear, polyGridJet, hrow, hp', hu'] using he
    · simp [Z, waveShear, polyGridJet, hrow]
  by_cases h : (e (π i)).1 = (e (π j)).1
  · by_cases hk : (e (π j)).2.val ≤ (e (π i)).2.val
    · simp [E, polyGridJet, u8RowMatrix, M, h, hk]
    · simp [E, polyGridJet, u8RowMatrix, M, h, hk]
  · simp [E, polyGridJet, u8RowMatrix, M, h]
end Q484.Local
