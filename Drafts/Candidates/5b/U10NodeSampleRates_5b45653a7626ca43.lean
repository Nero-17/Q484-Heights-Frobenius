import Q484.MixedFull.SampleNumerics
import Q484.Local.PlaceIndex
import Q484.Local.ReceivingCost

open scoped Classical

theorem Q484.Mixed.u10NodeSampleRates :
    ∀ {K F I T : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype T] (q : ℕ) [Fact q.Prime]
    (place : Ideal (NumberField.RingOfIntegers K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (S : Finset I) (c : ℕ) (R H Hbudget Brecv aMax cost recv arch : ℝ)
    (b : NumberField.FinitePlace F → ℝ),
    S.card = Fintype.card T →
    ⌈R^31⌉₊ ^ 2 ≤ Fintype.card T →
    (∀ w ∈ Q484.Local.receivingPlaces F place,
      b w = Q484.Local.receivingCost q Brecv w / Real.log 2) →
    0 ≤ aMax →
    let n := Fintype.card T
    let B := ⌈(Q484.Local.ballThreshold F + n * H) / Real.log 2⌉₊
    let A := (2*(c:ℝ)+2)*((n:ℝ)+c+1)
    let recvHeight := Brecv / Real.log 2
    ((B:ℝ) + Hbudget + c*(n:ℝ)^2 + A) * Real.log 2 ≤ cost →
    max (B:ℝ) (recvHeight+c*(n:ℝ)^2) ≤ recv →
    aMax + A ≤ arch →
    ⌈R^31⌉₊ ^ 2 ≤ S.card ∧ R^31 ≤ (⌈R^31⌉₊ : ℝ) ∧
    (∀ v : ↥(IsDedekindDomain.primesOverFinset place (NumberField.RingOfIntegers F)),
      b (NumberField.FinitePlace.mk (Q484.Division.vPrime (NeZero.ne place) v)) =
        Q484.Local.receivingCost q recvHeight
          (NumberField.FinitePlace.mk (Q484.Division.vPrime (NeZero.ne place) v))) ∧
    Q484.Local.ballThreshold F + S.card * H ≤ (B:ℝ) * Real.log 2 ∧
    0 ≤ A ∧
    1 + c * (((S.card : ℝ)+1)^c * (((S.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ)^A ∧
    ((B:ℝ) + Hbudget + Real.log ((S.card.factorial : ℝ)^c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
    max ((2:ℝ)^B) ((2:ℝ)^recvHeight * (S.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
    (2:ℝ)^aMax + c * (((S.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((S.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch := by
  intro K F I T _ _ _ _ _ _ q _ place _ _ S c R H Hbudget Brecv aMax cost recv arch b
  intro hcard hsize hr ha n B A recvHeight hc hv hu
  refine ⟨by rw [hcard]; exact hsize, Nat.le_ceil _, ?_, ?_⟩
  · intro v
    have hv' : NumberField.FinitePlace.mk (Q484.Division.vPrime (NeZero.ne place) v) ∈
        Q484.Local.receivingPlaces F place := ((Q484.Local.receivingIndex F place) v).property
    rw [hr _ hv']
    unfold Q484.Local.receivingCost recvHeight
    ring
  · rw [hcard]
    exact Q484.Mixed.sampleNumerics n c (Q484.Local.ballThreshold F + n * H)
      Hbudget recvHeight aMax cost recv arch ha hc hv hu
