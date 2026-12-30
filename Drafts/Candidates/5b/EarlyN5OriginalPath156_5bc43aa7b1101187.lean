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

theorem earlyN5OriginalPath156 {Ξ X K : Type} [Field K] [Fintype X] [DecidableEq X]
    {b s k m n : ℕ} (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (T L E : Ξ → Matrix X X ℂ) (err fee : ℕ) (B tol : ℝ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ)
    (C : Bool → Fin (b*s) × Bool → Matrix X X ℂ) :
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
        ((word z).map (fun t => (C false t - C true t).rank)).sum + fee := by
  intro table A p ht hp
  constructor
  · rintro ⟨i,v⟩ l hl
    simpa only [Fin.rev_rev] using ht (i.rev,v) l hl
  · intro z
    simpa only [word, p, List.ofFn_eq_map, List.map_map, Function.comp_def, Fin.rev_rev] using hp z

end Q484.Upper
