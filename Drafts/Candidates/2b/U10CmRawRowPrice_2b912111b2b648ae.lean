import Q484.HeightFull.ChosenJetIdealRows
import Q484.MixedFull.CorrectionNumerics

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem Q484.Mixed.u10CmRawRowPrice :
open Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division in
open scoped NumberField Classical in
∀ {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (J : ℕ) (values : S → I → (Fin d → ℕ) → F)
    (R : ℝ) (c : ℕ) (price : ℝ),
    let a := fun u y k (_ : Unit) => values u y k
    ∀ (sample : Finset I) (p : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ)
    (recvHeight aMax : ℝ)
    (D : I → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (r : I → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ u y k, (∑ j,k j) ≤ J → ∀ m, IdealClears (D y) (a u y k m))
    (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
    (hall : ∀ (v : InfinitePlace F) u y k, (∑ j,k j) ≤ J → ∀ m,
      ‖v.embedding (a u y k m)‖ ≤ Real.exp (r y v))
    (hgood : ∀ (v : InfinitePlace F) u y, y ∉ bad' v → ∀ k, (∑ j,k j) ≤ J → ∀ m,
      ‖v.embedding (a u y k m)‖ ≤ Real.exp (s v))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ n : ℕ,
      D y ≤ v.maximalIdeal.asIdeal ^ n → L ≤ v.maximalIdeal.asIdeal ^ n)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ bad v.val →
      ∀ k, (∑ j,k j) ≤ J → ∀ m,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (a u y k m)‖ ≤
        (2:ℝ)^recvHeight)
    (hcost : ∀ y, normalizedLogNorm (D y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H)
    (sparse : sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
      (∀ l (x : I), (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      (∀ l (x : I), (sample.filter fun y => x+y ∈ bad' l).card ≤ c))
    (hH : 0 ≤ H) (hrecv : 0 ≤ recvHeight) (ha : 0 ≤ aMax)
    (hmax : ∀ v, s v / Real.log 2 ≤ aMax),
    let Z := price / 4
    1 ≤ Z →
    ballThreshold F + sample.card * H ≤ (Z-1)*Real.log 2 →
    (normalizedLogNorm L + coefficientCost ∅ (fun _ => 0) s) / Real.log 2 + recvHeight ≤ Z →
    recvHeight ≤ Z → aMax ≤ Z →
    1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ Z →
    Real.log ((sample.card.factorial : ℝ)^c) / Real.log 2 ≤ Z →
    jetRowCosts q place J a R c (price*Real.log 2) price price := by
  intro F I S _ _ _ _ d _ _ _ Base _ _ _ q _ place _ _ J values R c price a
    sample p bad bad' H recvHeight aMax D L r s hD hL hclear hr hs hall hgood
    hord hrec hcost sparse hH hrecv ha hmax Z hZ hcap hb hrc ham hslot hfac
  have eq : 4 * Z = price := by unfold Z; ring
  have half : 2 * Z ≤ price := by linarith
  obtain ⟨bits, hbits, joint, finite, arch⟩ :=
    Q484.Mixed.correctionNumerics sample.card c _ _ recvHeight aMax Z
      (price * Real.log 2) price price hZ hcap hb hrc ha ham hslot hfac
      (by rw [eq]) half half
  obtain ⟨hne, hp, hR, hf, hi⟩ := sparse
  exact Q484.HeightGrid.chosenJetIdealRows q place J a R c (price * Real.log 2) price price
    sample p bits bad bad' H Z recvHeight aMax D L r s hD hL hclear hr hs hall hgood
    hord hrec hcost ⟨hne, hp, hR, hf, hi, hH, hbits, zero_le_one.trans hZ, hslot,
      hrecv, hmax, joint, finite, arch⟩
