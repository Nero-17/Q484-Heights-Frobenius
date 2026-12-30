import Q484.Scales.CoordinateGrid
import Q484.Smooth.WordLocal
namespace Q484.Smooth
open Filter Q484.Scales
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem earlyN5ReversePayment145 {m : ℕ → ℕ} {power d : ℕ}
    (actual : ∀ᶠ idx in atTop,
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
    (L E : Ξ → Matrix X X ℂ)
    (table : ∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol),
      let word := fun (i : Fin steps) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank)).sum +
        steps * ((N^total * H)/(8*U^500)))
    (grid : ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let total := d^power * ⌈X M^3⌉₊^power
      let steps := total * gridS power M
      let R₀ := smoothR M
      ∀ (H dim err : ℕ) (correction : Fin steps → ℕ),
        dim = N^total * H → (err : ℝ) * R₀^3 ≤ dim →
        let p := List.ofFn (fun j : Fin steps => j.rev)
        let fee := (waveIndices (gridY M)).card*(power*(3*2^power)*(dim / ⌊R₀⌋₊^3))
        0 < steps ∧ steps+1 ≤ U ∧ err ≤ dim / ⌊R₀⌋₊^3 ∧
        steps * ((N^total*H)/(8*U^500)) ≤ dim/(8*U^499) ∧
        (p.map (fun j => correction j + fee)).sum ≤
          (p.map correction).sum + dim/(8*U^499)) :
    ∀ᶠ idx in atTop,
      let M := m idx
      let N := M^power
      let U := auxU power M
      let total := d^power * ⌈X M^3⌉₊^power
      let steps := total * gridS power M
      let n := ⌊gridY M^3/2⌋₊
      ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
        (H err : ℕ) (hdim : Fintype.card X = N^total * H)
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
    (L E : Ξ → Matrix X X ℂ)
    (table : ∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol),
      let word := fun (i : Fin steps) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank)).sum +
        Fintype.card X / (8*U^499) := by
  filter_upwards [actual, grid] with idx original paid
  intro M N U total steps n X Ξ K _ _ _ H err hdim price tol B r digits hd encode digitsOf hfreq τ Z T correction z L E table word p w
  have path := original steps total H err hdim price tol B r digits hd encode digitsOf hfreq τ Z T correction z L E table
  have account := paid H (Fintype.card X) err
    (fun j => (correction false j - correction true j).rank) hdim price
  exact ⟨path.1, path.2.trans (Nat.add_le_add_left account.2.2.2.1 _)⟩

end Q484.Smooth
