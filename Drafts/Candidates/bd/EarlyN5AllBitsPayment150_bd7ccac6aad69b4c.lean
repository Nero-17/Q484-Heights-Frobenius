import Q484.Smooth.WordLocal
import EarlyN5StationPayment142
import EarlyN5PhysicalPayment140
namespace Q484.Smooth
open Filter Q484.Scales
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem earlyN5AllBitsPayment150 (shared : ∀ {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n err : ℕ) (R₀ tol B : ℝ) (r : Fin s → ℕ)
    (d : Fin s × Bool → ℕ → Fin k → ℤ)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin s × Bool → ℤ → List Ξ)
    (hd : ∀ t, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d t a j) j p).natAbs ≤ m)
    (hfreq : ∀ t, ∀ a ∈ Finset.range (2*n+1),
      digits t ((2 : ℤ)^(r t.1) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d t a)).map (encode t))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (C : Bool → Fin s × Bool → Matrix X X ℂ)
    (physical : ∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = T j + L + E ∧
      L.rank ≤ err ∧ (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol)
    (price : (err : ℝ) * R₀^3 ≤ Fintype.card X),
    ∃ L E : Ξ → Matrix X X ℂ,
      (∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
        (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
        (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ∀ z : Fin s → Bool,
      let bits := fun j : Fin s => z j.rev
      let tag := fun j : Fin s => (j,bits j)
      let digitsOf := fun j => digits (tag j)
      let correction := fun b j => C b (tag j)
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin s => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (bits i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ∀ R : ℕ, 0 < R → (R : ℝ) ≤ R₀ →
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank +
        (2*n+1) * (k * (3 * 2^k) * (Fintype.card X / R^3)))).sum)
    {m D : ℕ → ℕ} (h : PaperScale m D)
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
    (d : Fin steps × Bool → ℕ → Fin power → ℤ)
    (encode : Fin steps × Bool → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
    (digits : Fin steps × Bool → ℤ → List Ξ)
    (hd : ∀ t, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor M (d t a j) j p).natAbs ≤ M)
    (hfreq : ∀ t, ∀ a ∈ Finset.range (2*n+1),
      digits t ((2 : ℤ)^(r t.1) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters M (d t a)).map (encode t))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (C : Bool → Fin steps × Bool → Matrix X X ℂ)
    (physical : ∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = T j + L + E ∧
      L.rank ≤ err ∧ (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol),
    ∃ L E : Ξ → Matrix X X ℂ,
      (∀ i l, Q484.Smooth.boundedLetter M l → let j := encode i l
        (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
        (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ∀ z : Fin steps → Bool,
      let bits := fun j : Fin steps => z j.rev
      let tag := fun j : Fin steps => (j,bits j)
      let digitsOf := fun j => digits (tag j)
      let correction := fun b j => C b (tag j)
      let word := fun (i : Fin steps) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (bits i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank)).sum +
        steps * ((N^total * H)/(8*U^500)) := by
  filter_upwards [earlyN5StationPayment142 (@earlyN5PhysicalPayment140) h hp] with idx budget
  intro M N U n X Ξ K _ _ _ steps total H err hdim price tol B r d encode digits hd hfreq τ Z T C physical
  obtain ⟨L,E,table,paths⟩ :=
    shared M n err (smoothR M) tol B r d encode digits hd hfreq τ Z T C physical price
  refine ⟨L,E,table,?_⟩
  intro z bits tag digitsOf correction word p w
  obtain ⟨hpos,hle,_,_,hpay⟩ := budget total H (Fintype.card X) err steps
    (fun i => (correction false i - correction true i).rank) hdim price
  exact ⟨(paths z).1, ((paths z).2 ⌊smoothR M⌋₊ hpos hle).trans hpay⟩

end Q484.Smooth
