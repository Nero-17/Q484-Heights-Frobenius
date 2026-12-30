import Q484.MixedFull.OriginalNodeRaw
import Q484.MixedFull.JetRowCosts

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Mixed.u10OriginalNodeTrim :
    ∀ {K F A B I : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [AddCommGroup I] [Fintype I] [DecidableEq I] [Nonempty I]
    {n d J m : ℕ} [Fintype ((A × B) × Q484.CompareFull.BoundedFrequency d m)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (NumberField.RingOfIntegers K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (fw : Q484.Local.complexBallApproximation F)
    (a : Q484.Criterion.BoundedAlphabet (A × B) d m → I → (Fin d → ℕ) →
      MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
    (R : ℝ) (c : ℕ) (cost H limit : ℝ),
    let Pairs := (A × B) × Q484.CompareFull.BoundedFrequency d m
    let Y := Q484.Smooth.JetIndex d J × I
    let places := IsDedekindDomain.primesOverFinset place (NumberField.RingOfIntegers F)
    let embed := fun v => algebraMap F (Q484.Division.receiveField F p place v)
    let original := Q484.Criterion.boundedExtension m (fun _ : Unit => fun u =>
      Q484.Arch.shiftedJet (Q484.Smooth.jetIndices d J) (Q484.Smooth.globalJetOrder I d J) 1
        (fun x j => Q484.PositiveSection.zeroSpecialize (a u x j))) ()
    let raw := fun w : Pairs => original (Q484.ReceivingFull.trueIndex (Q484.Mixed.nodeDigit w))
    0 ≤ R →
    Q484.Mixed.jetRowCosts p place J
      (fun (w : Pairs) x j b => (Q484.PositiveSection.zeroSpecialize (a (Q484.Mixed.nodeDigit w) x j)).coeff b)
      R c cost H limit →
    letI : DecidableEq (Q484.Smooth.JetIndex d J) := Classical.typeDecidableEq _
    ∃ trim : Matrix Y Y F,
      ((1 - trim).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
      (∀ w (τ : F →+* ℂ) i j b,
        ‖τ (((raw w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff b)‖ ≤ (2:ℝ)^limit) ∧
      Q484.Local.jointEnvelope (K := F) (fun z => ∃ w i j b,
        ((raw w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff b = z) cost ∧
      ∀ (v : ↥places) (point : Fin n → Q484.Division.receiveField F p place v),
        (∀ x, ‖point x‖ ≤ 1) → ∀ (π : Equiv.Perm Y) w i j,
        ‖(((((Q484.Local.waveShear π (raw w)).map (MvPolynomial.map (embed v))).map
          (MvPolynomial.eval point)) * (Q484.Local.waveShear π trim).map (embed v)) i j)‖ ≤ (2:ℝ)^H := by
  intro K F A B I _ _ _ _ _ _ _ _ _ n d J m _ p _ place _ _ fw a R c cost H limit
  intro Pairs Y places embed original raw hr data
  classical
  let rows := fun (w : Pairs) (x : I) (j : Fin d → ℕ) =>
    Q484.PositiveSection.zeroSpecialize (a (Q484.Mixed.nodeDigit w) x j)
  have hraw : raw = fun w : Pairs => Q484.Mixed.productJet J (rows w) := by
    funext w
    exact Q484.ChartPhysical.discWordTrue m
      (fun u => Q484.Arch.shiftedJet (Q484.Smooth.jetIndices d J)
        (Q484.Smooth.globalJetOrder I d J) 1
        (fun x j => Q484.PositiveSection.zeroSpecialize (a u x j))) (Q484.Mixed.nodeDigit w)
  obtain ⟨trim, hrank, henv, hrecv, harch⟩ :=
    Q484.Mixed.polynomialJetCosts (J := J) p place fw hr rows data
  rw [hraw]
  let rankBound := fun dec : DecidableEq (Q484.Smooth.JetIndex d J) =>
    letI : DecidableEq (Q484.Smooth.JetIndex d J) := dec
    (((1 : Matrix (Q484.Smooth.JetIndex d J × I) (Q484.Smooth.JetIndex d J × I) F) - trim).rank : ℝ) *
      R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c : ℝ))
  have htransport : rankBound (Classical.typeDecidableEq _) :=
    (congrArg rankBound (Subsingleton.elim
      (inferInstance : DecidableEq (Q484.Smooth.JetIndex d J))
      (Classical.typeDecidableEq _))).mp hrank
  refine ⟨trim, htransport, fun w τ i j b => harch τ w i j b, henv, ?_⟩
  intro v point hx π w i j
  exact Q484.Mixed.trimSample_unit (embed v) point π (Q484.Mixed.productJet J (rows w)) trim
    (by positivity) hx (hrecv v w) i j
