import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Expansion
import Q484.Smooth.Normalize
import Q484.Upper.FieldSlice

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem earlyN5FieldRemainder154
    {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    {s d : ℕ} (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (terms : Fin s × Bool → List (K × List Ξ)) (corr : Fin s × Bool → Matrix X X K)
    (w : (Fin s → Fin 2) ≃ (Fin s → Bool))
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (E : Ξ → Matrix X X ℂ) (S : Bool → Fin s × Bool → Matrix X X ℂ)
    (loss : (Fin s → Bool) → ℕ) (bound : ℝ) :
    let actual := fun t => station (fun l => (Z l).map τ)
      ((terms t).map fun c => (τ c.1,c.2)) + (corr t).map τ
    let middle := fun t => station (fun l => (Z l).map τ - E l)
      ((terms t).map fun c => (τ c.1,c.2)) + (corr t).map τ
    let read := fun (B : Fin s × Bool → Matrix X X ℂ) z =>
      Matrix.of fun i j => sliceK B word (out.map τ) (input.map τ) (z,i,j)
    (∃ low : (Fin s → Fin 2) → Matrix (ChainEnd s d) (ChainEnd s d) ℂ,
      (∀ b, (low b).rank ≤ loss (w b)) ∧
      ∀ b i j, τ (fieldArray Z terms corr (word ∘ w) out input
        ((sliceIndex s d).symm (b,i,j))) - read (S true) (w b) i j =
        low b i j + (read actual (w b) i j - read (S false) (w b) i j)) →
    Real.sqrt (∑ a, ‖sliceK actual word (out.map τ) (input.map τ) a -
      sliceK middle word (out.map τ) (input.map τ) a‖ ^ 2) ≤ bound →
    ∃ low : (Fin s → Fin 2) → Matrix (ChainEnd s d) (ChainEnd s d) ℂ,
      ∃ err : ((Fin s → Fin 2) × ChainEnd s d × ChainEnd s d) → ℂ,
      (∀ b, (low b).rank ≤ loss (w b)) ∧
      Real.sqrt (∑ a, ‖err a‖ ^ 2) ≤ bound ∧
      ∀ b i j, τ (fieldArray Z terms corr (word ∘ w) out input
        ((sliceIndex s d).symm (b,i,j))) - read (S true) (w b) i j =
        low b i j + err (b,i,j) + (read middle (w b) i j - read (S false) (w b) i j) := by
  intro actual middle read hfield hnorm
  obtain ⟨low, hr, he⟩ := hfield
  let e := Equiv.prodCongr w (Equiv.refl (ChainEnd s d × ChainEnd s d))
  let diff := fun a => sliceK actual word (out.map τ) (input.map τ) a -
    sliceK middle word (out.map τ) (input.map τ) a
  refine ⟨low, fun a => diff (e a), hr, ?_, ?_⟩
  · have hs := Equiv.sum_comp e (fun a => ‖diff a‖ ^ 2)
    exact (congrArg Real.sqrt hs).le.trans hnorm
  · intro b i j
    rw [he b i j]
    change _ = low b i j + (read actual (w b) i j - read middle (w b) i j) +
      (read middle (w b) i j - read (S false) (w b) i j)
    abel

end Q484.Upper
