import EarlyN5PhysicalError138
import EarlyN5StationPayment142
import EarlyN5PhysicalPayment140
namespace Q484.Smooth
open Filter Q484.Scales
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem earlyN5InstalledPayment147 {m D : ℕ → ℕ} (h : PaperScale m D)
    {power : ℕ} (hp : 2 ≤ power) :
    ∀ᶠ idx in atTop,
      let M := m idx
      let N := M^power
      let U := auxU power M
      let n := ⌊gridY M^3/2⌋₊
      ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
        (steps total H err : ℕ) (hdim : Fintype.card X = N^total * H)
        (price : (err : ℝ) * (smoothR M)^3 ≤ Fintype.card X)
        (tol B : ℝ) (r : Fin steps → ℕ)
    (d : Fin steps → ℕ → Fin power → ℤ)
    (hd : ∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor M (d i a j) j p).natAbs ≤ M)
    (encode : Fin steps → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
    (digitsOf : Fin steps → ℤ → List Ξ)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters M (d i a)).map (encode i))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (correction : Bool → Fin steps → Matrix X X ℂ) (z : Fin steps → Bool)
    (physical : ∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = T j + L + E ∧
        L.rank ≤ err ∧ (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol),
    ∃ L E : Ξ → Matrix X X ℂ,
      (∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      let word := fun (i : Fin steps) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank)).sum +
        steps * ((N^total * H)/(8*U^500)) := by
  filter_upwards [earlyN5StationPayment142 (@earlyN5PhysicalPayment140) h hp] with idx budget
  intro M N U n X Ξ K _ _ _ steps total H err hdim price tol B r d hd encode digitsOf hfreq τ Z T correction z physical
  obtain ⟨L,E,table,he,hcost⟩ :=
    Q484.Compression.BoxInputs.earlyN5PhysicalError138 M n err (smoothR M) tol B
      r d hd encode digitsOf hfreq τ Z T correction z physical price
  obtain ⟨hpos,hle,_,_,hpay⟩ := budget total H (Fintype.card X) err steps
    (fun i => (correction false i - correction true i).rank) hdim price
  exact ⟨L,E,table,he,(hcost ⌊smoothR M⌋₊ hpos hle).trans hpay⟩

end Q484.Smooth
