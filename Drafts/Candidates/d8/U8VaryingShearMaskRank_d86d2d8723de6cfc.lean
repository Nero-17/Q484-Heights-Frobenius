import U8PoleUnusedEntryMatch
import U8PoleUnusedCorrectionRank
namespace Q484.Local
open Q484.Arch MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000 in
theorem u8VaryingShearMaskRank : (open Q484.Local Q484.Arch MvPolynomial in open scoped Classical in
∀ {F R W T V : Type} [Field F] [Fintype R] [DecidableEq R]
    {n N d : ℕ} [NeZero N] (S : Finset (Fin d → ℕ))
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × ↥S)
    (π : V → Equiv.Perm (Q484.Readout.FullGrid (Fin n) N))
    (rem : Finset R) (blocks : Finset (Finset R))
    (idx : R ≃ Σ g : ↥blocks ⊕ ↥rem, Fin (greedyWidth rem blocks g))
    (pole : V → R → Prop)
    (b : W → R → (Fin d → ℕ) → MvPolynomial T F),
    ∀ (C : Matrix (R × ↥S) (R × ↥S) F) (c width poleCost : ℕ),
    rem.card * width < Fintype.card R →
    (1 - C).rank * width ≤ 2 * c * Fintype.card (R × ↥S) →
    ∀ v : V,
    let E := (π v).trans e
    let unusedRow := fun r => ∃ z : ↥rem, (idx r).1 = Sum.inr z
    let unused := Finset.univ.image (fun z : ↥rem × ↥S =>
      E.symm (idx.symm ⟨.inr z.1, (0 : Fin 1)⟩, z.2))
    let poles := fun w => Finset.univ.filter fun i => pole w (E i).1
    let M := fun (u : W × (T →₀ ℕ)) r => Matrix.of fun i j : ↥S =>
      if j.val ≤ i.val then (b u.1 r (i.val - j.val)).coeff u.2 else 0
    let Z := fun w (u : W × (T →₀ ℕ)) => Matrix.of fun i j =>
      (waveShear (π v) ((polyGridJet S (fun r k =>
        if unusedRow r then 0 else if pole w r then 0 else b u.1 r k)).submatrix e e) i j).coeff u.2
    let masked := fun u r => Sum.elim (fun _ : ↥blocks => M u r)
      (fun _ : ↥rem => (0 : Matrix ↥S ↥S F)) (idx r).1
    (poles v).card * N^2 ≤ poleCost * Fintype.card (R × ↥S) →
    (poles v ∪ unused).card * width * N^2 ≤
      (poleCost * width + N^2) * Fintype.card (R × ↥S) ∧
    ∀ (s : Finset (W × (T →₀ ℕ))) (x : W × (T →₀ ℕ) → F),
      ((∑ u ∈ s, x u • Z v u) -
        ∑ u ∈ s, x u • ((u8RowMatrix (masked u) * C).submatrix E E)).rank * width * N^2 ≤
          ((2 * c + 1) * N^2 + poleCost * width) * Fintype.card (R × ↥S)) := by
  intro F R W T V _ _ _ n N d _ S e π rem blocks idx pole b C c width poleCost hrem hc
  intro v E unusedRow unused poles M Z masked hp
  exact u8PoleUnusedCorrectionRank (V := Unit) E rem blocks idx M C c width poleCost
    hrem hc (fun _ => poles v) (fun _ => hp) (fun _ => Z v)
    (fun _ => u8PoleUnusedEntryMatch S e (π v) rem blocks idx pole b v) ()
end Q484.Local
