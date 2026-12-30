import Q484.Scales.CoordinateGrid
import Q484.Smooth.FlattenDigits
import Q484.Smooth.Kernel
import Q484.Smooth.WordLocal
namespace Q484.Smooth
open Filter Q484.Scales
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem earlyN5SharedFrequency147 {m : ℕ → ℕ} {power d : ℕ}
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
    (sample : ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let total := d^power * ⌈X M^3⌉₊^power
      let s := gridS power M
      let n := ⌊gridY M^3/2⌋₊
      ∀ {Ξ : Type} (encode : Fin (total*s) × Bool → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
        (digits : Fin (total*s) × Bool → ℤ → List Ξ),
      (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * n → ∃ v : Fin power → ℤ,
        (∀ p q, (digitFactor M (v p) p q).natAbs ≤ M) ∧
        u = (∑ p, ∏ q, digitFactor M (v p) p q) ∧
        digits t u = (digitLetters M v).map (encode t)) →
      let r := fun j : Fin (total*s) => waveBit (m := total) (s := s) (j,false)
      ∃ table : Fin (total*s) × Bool → ℕ → Fin power → ℤ,
        ∀ z : Fin (total*s) → Bool, ∀ j, ∀ a ∈ waveIndices (gridY M),
          let t := (j,z j)
          let u := (2 : ℤ)^(r j) * kernelFreq n a
          u.natAbs < N ∧
          (∀ p q, (digitFactor M (table t a p) p q).natAbs ≤ M) ∧
          u = (∑ p, ∏ q, digitFactor M (table t a p) p q) ∧
          digits t u = (digitLetters M (table t a)).map (encode t) ∧
          (digits t u).length ≤ U) :
    ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let total := d^power * ⌈X M^3⌉₊^power
      let s := gridS power M
      let steps := total*s
      let n := ⌊gridY M^3/2⌋₊
      ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
        (H err : ℕ) (hdim : Fintype.card X = N^total * H)
        (price : (err : ℝ) * (smoothR M)^3 ≤ Fintype.card X)
        (tol B : ℝ)
        (encode : Fin steps × Bool → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
        (digits : Fin steps × Bool → ℤ → List Ξ)
        (hrep : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * n → ∃ v : Fin power → ℤ,
          (∀ p q, (digitFactor M (v p) p q).natAbs ≤ M) ∧
          u = (∑ p, ∏ q, digitFactor M (v p) p q) ∧
          digits t u = (digitLetters M v).map (encode t))
        (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T L E : Ξ → Matrix X X ℂ)
        (table : ∀ t l, boundedLetter M l → let j := encode t l
          (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
          (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol)
        (correction : Bool → Fin steps → Matrix X X ℂ) (z : Fin steps → Bool),
      let r := fun j : Fin steps => waveBit (m := total) (s := s) (j,false)
      let digitsOf := fun j : Fin steps => digits (j,z j)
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
  filter_upwards [actual, sample] with i cost freq
  intro M N U total s steps n X Ξ K _ _ _ H err hdim price tol B encode digits hrep τ Z T L E table correction z r digitsOf
  obtain ⟨v,hv⟩ := freq encode digits hrep
  exact cost steps total H err hdim price tol B r (fun j => v (j,z j))
    (fun j a ha => (hv z j a ha).2.1) (fun j => encode (j,z j)) digitsOf
    (fun j a ha => (hv z j a ha).2.2.2.1) τ Z T correction z L E
    (fun j => table (j,z j))
end Q484.Smooth
