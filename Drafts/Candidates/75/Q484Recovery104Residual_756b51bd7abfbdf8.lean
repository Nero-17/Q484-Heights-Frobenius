import Q484.Smooth.TestStation
import Q484.Compression.ChainBudget
import Q484.Smooth.Expansion

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 3000000

theorem recovery104Residual {X L Ξ : Type} [Fintype X] [DecidableEq X]
    (N s m H V : ℕ) (x : ℝ)
    (hx : 1024 ≤ x) (hu : 2*((V:ℝ)^400 + 2*V + 2) ≤ x)
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^V)
    (hs : m*s ≤ 2^V)
    (r : Fin (m*s) × Bool → ℕ)
    (digitsOf : Fin (m*s) × Bool → ℤ → List L)
    (sampled : Fin (m*s) × Bool → ℕ → List L)
    (code : L → Ξ) (data : Ξ → Matrix X X ℂ)
    (correction intended : Fin (m*s) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H m N s) X ℂ)
    (input : Matrix X (sliceEndpoint H m N s) ℂ)
    (R ε : ℝ) (ho : ∀ i j, ‖out i j‖ ≤ R)
    (hi : ∀ i j, ‖input i j‖ ≤ R) (he : 0 ≤ ε) :
    let n := ⌊x^3/2⌋₊
    let terms := Finset.range (2*n+1)
    let w := fun (i : Fin (m*s) × Bool) (a : ℕ) =>
      bitWeight centeredLength n a (cosineMass n) i.2
    let actual := fun i => correction i + ∑ a ∈ terms, w i a •
      (((digitsOf i ((2 : ℤ)^(r i) * kernelFreq n a)).map code).map data).prod
    let sample := fun i => correction i + ∑ a ∈ terms, w i a •
      (((sampled i a).map code).map data).prod
    let path := fun z : sliceWords m s => List.ofFn (fun j : Fin (m*s) => (j.rev,z j.rev))
    (∀ i, ∀ a ∈ terms, digitsOf i ((2 : ℤ)^(r i) * kernelFreq n a) = sampled i a) →
    (∀ i u v, entryApprox R ε (sample i u v) (intended i u v)) →
    (∀ p, slice intended path out input p = slice (testStation N s m H x) word 1 1 p) →
    ∀ p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s,
      ‖(out * ((path p.1).map actual).prod * input) p.2.1 p.2.2 - exactTest N s m H p‖ ≤
        (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
          (m*s+1 : ℕ) * R^(m*s)) * ε + 1 / (2 : ℝ)^(V^400+1) := by
  intro n terms w actual sample path freq hshift hgrid p
  have eq : actual = sample := by
    funext i
    unfold actual sample
    apply congrArg (correction i + ·)
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [freq i a ha]
  change ‖slice actual path out input p - exactTest N s m H p‖ ≤ _
  rw [eq, ← dist_eq_norm]
  refine (dist_triangle _ (slice intended path out input p) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm]
    simpa only [path, List.length_ofFn] using
      slice_error sample intended path out input R ε hshift ho hi he p
  · rw [dist_eq_norm, hgrid p]
    refine le_trans ?_ (testStation_error N s m H V x hx hu hc hs)
    exact Finset.single_le_sum (f := fun q =>
      ‖slice (testStation N s m H x) word 1 1 q - exactTest N s m H q‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ p)

end Q484.Compression
