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
set_option maxRecDepth 4096

theorem earlyN5PreReverse155 {Ξ X : Type} [Fintype X] [DecidableEq X]
    {b s k m n : ℕ}
    (d : Fin (b*s) × Bool → ℕ → Fin k → ℤ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (b*s) × Bool → ℤ → List Ξ)
    (hd : ∀ t, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (digitFactor m (d t a j) j p).natAbs ≤ m)
    (hf : ∀ t, ∀ a ∈ Finset.range (2*n+1),
      digits t ((2 : ℤ)^(waveBit (m := b) (s := s) t) * kernelFreq n a) =
        (digitLetters m (d t a)).map (encode t))
    (letter : Bool → Ξ → Matrix X X ℂ)
    (C : Bool → Fin (b*s) × Bool → Matrix X X ℂ) :
    let flip := fun t : Fin (b*s) × Bool => (t.1.rev,t.2)
    let r := fun j : Fin (b*s) => waveBit (m := b) (s := s) (j.rev,false)
    let A := fun c (t : Fin (b*s) × Bool) => C c (flip t) +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits (flip t) ((2 : ℤ)^(r t.1) * kernelFreq n a)).map (letter c)).prod
    (∀ t, ∀ a ∈ Finset.range (2*n+1), ∀ j p,
      (digitFactor m (d (flip t) a j) j p).natAbs ≤ m) ∧
    (∀ t, ∀ a ∈ Finset.range (2*n+1),
      digits (flip t) ((2 : ℤ)^(r t.1) * kernelFreq n a) =
        (digitLetters m (d (flip t) a)).map (encode (flip t))) ∧
    (∀ P : Ξ → Prop, (∀ t l, boundedLetter m l → P (encode (flip t) l)) ↔
      (∀ t l, boundedLetter m l → P (encode t l))) ∧
    ∀ c t, A c (flip t) = C c t +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits t ((2 : ℤ)^(waveBit (m := b) (s := s) t) * kernelFreq n a)).map (letter c)).prod := by
  intro flip r A
  refine ⟨fun t => hd (flip t), fun t => hf (flip t), ?_, ?_⟩
  · intro P
    constructor
    · intro h t l hl
      simpa only [flip, Fin.rev_rev, Prod.mk.eta] using h (flip t) l hl
    · exact fun h t => h (flip t)
  · intro c t
    simp only [A, flip, r, Fin.rev_rev, Prod.mk.eta, waveBit]

end Q484.Upper
