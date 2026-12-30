import Q484.MixedFull.OriginalNodeRaw
import Q484.MixedFull.JetRowCosts

theorem Q484.Mixed.n4PhysicalDiscTrim :
open Q484.Mixed Q484.Local Q484.Smooth Q484.Division Q484.CompareFull Q484.Criterion Q484.ReceivingFull Q484.PositiveSection NumberField IsDedekindDomain in
open scoped NumberField Classical in
∀ {A B F Base I : Type} [Field F] [NumberField F] [Field Base] [NumberField Base] [Algebra Base F]
  [AddCommGroup I] [Fintype I] [DecidableEq I] [Nonempty I]
  {n d J m : ℕ} [Fintype ((A × B) × BoundedFrequency d m)]
  (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
  [place.LiesOver (Ideal.span {(p : ℤ)})]
  (fw : complexBallApproximation F) (R : ℝ) (hr : 0 ≤ R) (s : ℕ) (cost H limit : ℝ)
  (a : BoundedAlphabet (A × B) d m → I → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F),
  let Pairs := (A × B) × BoundedFrequency d m
  let Y := JetIndex d J × I
  let original := boundedExtension m (fun _ : Unit => fun u =>
    productJet J (fun x j => zeroSpecialize (a u x j))) ()
  let raw₀ := fun w : Pairs => original (trueIndex (nodeDigit w))
  jetRowCosts p place J (fun (w : Pairs) y j t => (zeroSpecialize (a (nodeDigit w) y j)).coeff t)
    R s cost H limit →
  ∃ trim : Matrix Y Y F,
    ((1 - trim).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s:ℝ)) ∧
    jointEnvelope (K := F) (fun z => ∃ w i j t,
      ((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff t = z) cost ∧
    (∀ v w i j t, ‖algebraMap F (receiveField F p place v)
      (((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff t)‖ ≤ (2:ℝ)^H) ∧
    (∀ (τ : F →+* ℂ) w i j t, ‖τ (((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff t)‖ ≤ (2:ℝ)^limit) := by
  intro A B F Base I _ _ _ _ _ _ _ _ _ n d J m _ p _ place _ _ fw R hr s cost H limit a
  intro Pairs Y original raw₀ rows
  have hraw : raw₀ = fun w : Pairs => Q484.Mixed.productJet J
      (fun x j => Q484.PositiveSection.zeroSpecialize (a (Q484.Mixed.nodeDigit w) x j)) := by
    funext w
    exact Q484.ChartPhysical.discWordTrue m
      (fun u => Q484.Mixed.productJet J (fun x j => Q484.PositiveSection.zeroSpecialize (a u x j)))
      (Q484.Mixed.nodeDigit w)
  rw [hraw]
  exact Q484.Mixed.polynomialJetCosts (J := J) p place fw hr
    (fun (w : Pairs) x j => Q484.PositiveSection.zeroSpecialize (a (Q484.Mixed.nodeDigit w) x j)) rows
