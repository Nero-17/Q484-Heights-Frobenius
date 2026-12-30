import N4PhysicalDiscWordRaw

open CategoryTheory AlgebraicGeometry NumberField Q484.Mixed Q484.ReceivingFull Q484.Local Q484.Readout Q484.PositiveSection Q484.Geometry Q484.Arch Q484.Spread MvPolynomial
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
theorem Q484.Mixed.n4PhysicalDiscWordKeep :
open CategoryTheory AlgebraicGeometry NumberField Q484.Mixed Q484.ReceivingFull Q484.Local Q484.Readout Q484.PositiveSection Q484.Geometry Q484.Arch Q484.Spread MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F U : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (d b : ℕ) (H G B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (aeval (zeroTupleCoord C label x)) (X j) =
        letterCoordinates C 0 label i e Δ x j),
    jointEnvelope (K := F) (fun z => ∃ x, chartKeep C 0 label x ∧ ∃ j, zeroTupleCoord C label x j = z) B →
    let raw := fun u x j => discLetter h C label i e Δ (q u) A J x j
    jointEnvelope (K := F) (fun z => ∃ u x, ∃ j : Fin l → ℕ, (∑ t, j t) < J ∧ ∃ m, (raw u x j).coeff m = z)
      (zeroDiscHeight ρ n l A J (zeroWordHeight (Unit ⊕ (Option (Fin n) × ρ)) l (A+J) d b H G) +
       B * ((A+J+(d+(A+J)*b) : ℕ) : ℝ) +
       Real.log ((((A+J+(d+(A+J)*b) : ℕ) : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))) ∧
    ∀ u x (j : Fin l → ℕ), (∑ t, j t) < J → (raw u x j).totalDegree ≤ 2*(A+J)+A := by
  intro K F U _ _ _ _ V E ρ _ n N l _ base h C label i e Δ q A J W d b H G B hd he hc hw hjet hx raw
  let Y := {x : FullGrid (Fin n) N // chartKeep C 0 label x}
  let coord := fun y : Y => zeroTupleCoord C label y.val
  let a := fun y : Y => letterCoordinates C 0 label i e Δ y.val
  have hcoord : jointEnvelope (K := F) (fun z => ∃ y j, coord y j = z) B := by
    apply jointWithZero hx
    rintro _ ⟨y, j, rfl⟩
    exact Or.inr ⟨y.val, y.property, j, rfl⟩
  obtain ⟨env, deg⟩ := n4PhysicalDiscWordRaw h A J q W d b H G B hd he hc hw coord hcoord a
    (fun y => hjet y.val y.property)
  have eq (u : U) (y : Y) (j : Fin l → ℕ) :
      raw u y.val j = discJet h (coord y (.inl ())) A J (letterCoeff (q u) (a y)) j := by
    unfold raw coord discLetter zeroTupleCoord
    rw [ite_eq_left y.property, dite_eq_left y.property]
    rfl
  constructor
  · apply jointWithZero env
    rintro _ ⟨u, x, j, _, m, rfl⟩
    by_cases hy : chartKeep C 0 label x
    · exact Or.inr ⟨u, ⟨x, hy⟩, j, m, congrArg (fun p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F => p.coeff m) (eq u ⟨x, hy⟩ j).symm⟩
    · exact Or.inl (by simp [raw, discLetter, hy])
  · intro u x j _
    by_cases hy : chartKeep C 0 label x
    · exact (congrArg MvPolynomial.totalDegree (eq u ⟨x, hy⟩ j)).le.trans (deg u ⟨x, hy⟩ j)
    · simp [raw, discLetter, hy]
