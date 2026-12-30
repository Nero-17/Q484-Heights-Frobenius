import Q484.Scales.CoordinateGrid
import Q484.Smooth.FlattenDigits
import Q484.Smooth.Kernel
import Q484.Smooth.WordLocal
import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Expansion
import Q484.Smooth.Normalize
namespace Q484.Smooth
open Filter Q484.Scales
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem earlyN5RelabelEndpoint149 {m : ℕ → ℕ} {power d : ℕ}
    (shared : ∀ᶠ i in atTop,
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
        steps * ((N^total * H)/(8*U^500)))
    (transport : ∀ {X E Ξ : Type} [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E] {s n : ℕ}
    (r : Fin s → ℕ) (digits : Fin s × Bool → ℤ → List Ξ)
    (letter : Bool → Ξ → Matrix X X ℂ)
    (C : Bool → Fin s × Bool → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (z : Fin s → Bool) (loss : ℕ),
    let p := List.ofFn (fun j : Fin s => j.rev)
    let bits := fun j : Fin s => z j.rev
    let A := fun b (t : Fin s × Bool) => C b t +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits t ((2 : ℤ)^(r t.1) * kernelFreq n a)).map (letter b)).prod
    let path := fun b => (p.map (fun j => A b (j,bits j))).prod
    let station := fun b (t : Fin s × Bool) => A b (t.1.rev,t.2)
    let endpoint := fun b => Matrix.of fun i j => sliceK (station b) word out input (z,i,j)
    (path false - path true).rank ≤
      (p.map (fun j => (C false (j,bits j) - C true (j,bits j)).rank)).sum + loss →
    (∀ b, endpoint b = out * path b * input) ∧
    (endpoint false - endpoint true).rank ≤
      ((word z).map (fun t => (C false (t.1.rev,t.2) - C true (t.1.rev,t.2)).rank)).sum + loss) :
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
        {Y : Type} [Fintype Y] [DecidableEq Y]
        (C : Bool → Fin steps × Bool → Matrix X X ℂ)
        (out : Matrix Y X ℂ) (input : Matrix X Y ℂ) (z : Fin steps → Bool),
      let r := fun j : Fin steps => waveBit (m := total) (s := s) (j,false)
      let letter := fun b l => if b = true then T l else (Z l).map τ - E l
      let station := fun b (t : Fin steps × Bool) => C b (t.1.rev,t.2) +
        ∑ a ∈ waveIndices (gridY M), bitWeight centeredLength n a (cosineMass n) t.2 •
          ((digits (t.1.rev,t.2) ((2 : ℤ)^(r t.1.rev) * kernelFreq n a)).map (letter b)).prod
      let endpoint := fun b => Matrix.of fun i j => sliceK (station b) word out input (z,i,j)
      (endpoint false - endpoint true).rank ≤
        ((word z).map (fun t => (C false (t.1.rev,t.2) - C true (t.1.rev,t.2)).rank)).sum +
        steps * ((N^total * H)/(8*U^500)) := by
  filter_upwards [shared] with idx pay
  intro M N U total s steps n X Ξ K _ _ _ H err hdim price tol B encode digits hrep τ Z T L E table Y _ _ C out input z r letter station endpoint
  have cost := pay H err hdim price tol B encode digits hrep τ Z T L E table
    (fun b j => C b (j,z j.rev)) (fun j => z j.rev)
  exact (transport (n := n) r digits letter C out input z
    (steps * ((N^total * H)/(8*U^500))) cost.2).2
end Q484.Smooth
