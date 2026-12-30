import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Expansion
import Q484.Smooth.Normalize
import Q484.Upper.FieldSlice
import Q484.Smooth.WordLocal
import Q484.Smooth.WaveTransfer

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5InstalledOriginal157
    (restore : ∀ {Ξ X K : Type} [Field K] [Fintype X] [DecidableEq X]
    {b s k m n : ℕ} (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (T L E : Ξ → Matrix X X ℂ) (err fee : ℕ) (B tol : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ)
    (C : Bool → Fin (b*s) × Bool → Matrix X X ℂ),
    let table := fun j => (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol
    let A := fun (letter : Ξ → Matrix X X ℂ) c (t : Fin (b*s) × Bool) => C c t +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits t ((2 : ℤ)^(waveBit (m := b) (s := s) t) * kernelFreq n a)).map letter).prod
    let p := List.ofFn (fun i : Fin (b*s) => i.rev)
    (∀ t : Fin (b*s) × Bool, ∀ l, boundedLetter m l → table (encode (t.1.rev,t.2) l)) →
    (∀ z : Fin (b*s) → Bool,
      let tag := fun i : Fin (b*s) => (i.rev,z i.rev)
      ((p.map (fun i => A (fun j => (Z j).map τ - E j) false (tag i))).prod -
        (p.map (fun i => A T true (tag i))).prod).rank ≤
        (p.map (fun i => (C false (tag i) - C true (tag i)).rank)).sum + fee) →
    (∀ t l, boundedLetter m l → table (encode t l)) ∧
    ∀ z : Fin (b*s) → Bool,
      (((word z).map (A (fun j => (Z j).map τ - E j) false)).prod -
        ((word z).map (A T true)).prod).rank ≤
        ((word z).map (fun t => (C false t - C true t).rank)).sum + fee)
    {Ξ X K : Type} [Field K] [Fintype X] [DecidableEq X]
    {b s k m n : ℕ} (err fee : ℕ) (B tol : ℝ)
    (install : ∀ (r : Fin (b*s) → ℕ)
    (d : Fin (b*s) × Bool → ℕ → Fin k → ℤ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ)
    (hd : ∀ t, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d t a j) j p).natAbs ≤ M)
    (hfreq : ∀ t, ∀ a ∈ Finset.range (2*n+1),
      digits t ((2 : ℤ)^(r t.1) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d t a)).map (encode t))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (C : Bool → Fin (b*s) × Bool → Matrix X X ℂ)
    (physical : ∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = T j + L + E ∧
      L.rank ≤ err ∧ (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol),
    ∃ L E : Ξ → Matrix X X ℂ,
      (∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
        (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
        (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ∀ z : Fin (b*s) → Bool,
      let bits := fun j : Fin (b*s) => z j.rev
      let tag := fun j : Fin (b*s) => (j,bits j)
      let digitsOf := fun j => digits (tag j)
      let correction := fun b j => C b (tag j)
      let word := fun (i : Fin (b*s)) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin (b*s) => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (bits i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank)).sum +
        fee)
    (d : Fin (b*s) × Bool → ℕ → Fin k → ℤ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ)
    (hd : ∀ t, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (digitFactor m (d t a j) j p).natAbs ≤ m)
    (hf : ∀ t, ∀ a ∈ Finset.range (2*n+1),
      digits t ((2 : ℤ)^(waveBit (m := b) (s := s) t) * kernelFreq n a) =
        (digitLetters m (d t a)).map (encode t))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (C : Bool → Fin (b*s) × Bool → Matrix X X ℂ)
    (physical : ∀ i l, boundedLetter m l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = T j + L + E ∧
        L.rank ≤ err ∧ (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol) :
    ∃ L E : Ξ → Matrix X X ℂ,
    let table := fun j => (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol
    let A := fun (letter : Ξ → Matrix X X ℂ) c (t : Fin (b*s) × Bool) => C c t +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits t ((2 : ℤ)^(waveBit (m := b) (s := s) t) * kernelFreq n a)).map letter).prod
    (∀ t l, boundedLetter m l → table (encode t l)) ∧
    ∀ z : Fin (b*s) → Bool,
      (((word z).map (A (fun j => (Z j).map τ - E j) false)).prod -
        ((word z).map (A T true)).prod).rank ≤
        ((word z).map (fun t => (C false t - C true t).rank)).sum + fee := by
  let flip := fun t : Fin (b*s) × Bool => (t.1.rev,t.2)
  obtain ⟨L,E,table,paths⟩ := install
    (fun i => waveBit (m := b) (s := s) (i.rev,false))
    (d ∘ flip) (encode ∘ flip) (digits ∘ flip)
    (fun t => hd (flip t)) (fun t => hf (flip t))
    τ Z T (fun c => C c ∘ flip) (fun t => physical (flip t))
  refine ⟨L,E,restore (b := b) (s := s) (m := m) (n := n) τ Z T L E err fee B tol encode digits C table ?_⟩
  intro z
  exact (paths z).2

end Q484.Upper
