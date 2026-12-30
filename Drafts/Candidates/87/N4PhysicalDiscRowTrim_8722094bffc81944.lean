import N4PhysicalDiscFinitePad
import N4PhysicalDiscPadEnvelope
import N4PhysicalDiscRowCost
import N4PhysicalDiscTrim

open Q484.Mixed Q484.Criterion Q484.ReceivingFull Q484.PositiveSection Q484.Smooth Q484.CompareFull Q484.Division Q484.Local

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
theorem Q484.Mixed.n4PhysicalDiscRowTrim :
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
  ∀ (sample : Finset I) (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (cut : ℕ) (height bound finiteBudget recvHeight : ℝ) (b : FinitePlace F → ℝ),
  let D := 2 * (cut + J) + cut
  let mult := ((D:ℝ)+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n))
  let aa := polyGridBits (mult * bound)
  let cap := ⌈(ballThreshold F + sample.card * (height + Real.log mult)) / Real.log 2⌉₊
  let overhead := (2*(s:ℝ)+2)*((sample.card:ℝ)+s+1)
  sample.Nonempty → ⌈R^31⌉₊^2 ≤ sample.card →
  (∀ l (x : I), (sample.filter fun y => x+y ∈ bad l).card ≤ s) →
  (∀ l (x : I), (sample.filter fun y => x+y ∈ bad' l).card ≤ s) →
  0 ≤ height + Real.log mult → 0 ≤ bound →
  (∀ i, jointEnvelope (K := F) (fun z => ∃ (w : Pairs), ∃ k, (∑ j, k j) < J ∧ ∃ t,
    (a (nodeDigit w) i k).coeff t = z) height) →
  (∀ (w : Pairs) i k, (∑ j, k j) < J → (a (nodeDigit w) i k).totalDegree ≤ D) →
  (∀ (l : InfinitePlace F) (w : Pairs) i, i ∉ bad' l → ∀ k, (∑ j, k j) < J → ∀ t,
    ‖l.embedding ((a (nodeDigit w) i k).coeff t)‖ ≤ bound) →
  (∀ (l : FinitePlace F) (w : Pairs) i, i ∉ bad l → ∀ k ∈ jetIndices d J, ∀ t,
    l ((a (nodeDigit w) i k).coeff t) ≤ (2:ℝ)^b l) →
  (∀ v, 0 ≤ b v) →
  (∀ t, coefficientCost t b (fun _ => 0) ≤ finiteBudget) →
  (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
    receivingCost p recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) →
  ((cap:ℝ) + (finiteBudget + aa) + s*(sample.card:ℝ)^2 + overhead) * Real.log 2 ≤ cost →
  max (cap:ℝ) (recvHeight+s*(sample.card:ℝ)^2) ≤ H →
  aa + overhead ≤ limit →
  ∃ trim : Matrix Y Y F,
    ((1 - trim).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s:ℝ)) ∧
    jointEnvelope (K := F) (fun z => ∃ w i j t,
      ((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff t = z) cost ∧
    (∀ v w i j t, ‖algebraMap F (receiveField F p place v)
      (((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff t)‖ ≤ (2:ℝ)^H) ∧
    (∀ (τ : F →+* ℂ) w i j t, ‖τ (((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) i j).coeff t)‖ ≤ (2:ℝ)^limit) := by
  intro A B F Base I _ _ _ _ _ _ _ _ _ n d J m _ p _ place _ _ fw R hr s cost H limit a
  intro Pairs Y original raw₀ sample bad bad' cut height bound finiteBudget recvHeight b D mult aa cap overhead hs hp hf ha hh hb henv hd har hfin hnon hbudget hrate hc hr' hu
  let padded := fun u i (k : Fin d → ℕ) => if (∑ j, k j) < J then a u i k else 0
  obtain ⟨heq,reg⟩ := n4PhysicalDiscFinitePad (J := J) (fun w : Pairs => a (nodeDigit w)) bad b hfin
  classical
  let badAt (i : I) (v : NumberField.InfinitePlace F) : Finset Unit :=
    if i ∈ bad' v then {()} else ∅
  let padAt := fun i : I => n4PhysicalDiscPadEnvelope (J := J)
    (fun (w : Pairs) (_ : Unit) => a (nodeDigit w) i) (badAt i) cut height bound hb
    (by
      apply jointWithZero (henv i)
      rintro _ ⟨w, _, k, hk, t, rfl⟩
      exact Or.inr ⟨w, k, hk, t, rfl⟩)
    (fun w _ => hd w i)
    (fun v w unit hv => har v w i (by
      intro hi
      exact hv (by cases unit; simp [badAt, hi])))
  have rows := n4PhysicalDiscRowCost (J := J) p place (fun w : Pairs => padded (nodeDigit w)) sample bad bad' R s cut (height + Real.log mult) bound finiteBudget recvHeight cost H limit b hs hp hf ha hh hb (fun i => (padAt i).1 ()) reg (fun w i => (padAt i).2.1 w ()) (fun l w i hi => (padAt i).2.2 l w () (by simp [badAt, hi])) hnon hbudget hrate hc hr' hu
  have out := n4PhysicalDiscTrim (A := A) (B := B) (m := m) (J := J) p place fw R hr s cost H limit padded rows
  let rawP := fun w : Pairs => boundedExtension m (fun _ : Unit => fun u =>
    productJet J (fun x j => zeroSpecialize (padded u x j))) () (trueIndex (nodeDigit w))
  have he : raw₀ = rawP := by
    funext w
    exact (Q484.ChartPhysical.discWordTrue m (fun u => productJet J (fun x j => zeroSpecialize (a u x j))) (nodeDigit w)).trans ((heq w).symm.trans (Q484.ChartPhysical.discWordTrue m (fun u => productJet J (fun x j => zeroSpecialize (padded u x j))) (nodeDigit w)).symm)
  rw [he]
  exact out
