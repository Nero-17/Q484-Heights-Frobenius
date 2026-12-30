import Q484.Tensor.EntryRelabel
import Q484.Spectral.SampleTraceRound
import Q484.Spectral.Dyadic
namespace Q484.Spectral
open Q484.Tensor Filter Real
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem n50ZeroExtendTransfer :
∀ (n d t b : ℕ → ℕ) (U δ η : ℕ → ℝ)
    (Z : ∀ i, EuclideanSpace ℂ (StationStreams (n i) (d i) (t i)))
    (s : ∀ i, ChainEntries (n i) (d i) (t i) → Finset ℤ)
    (c : ∀ i, ChainEntries (n i) (d i) (t i) → ℤ → ℤ),
    let c₀ : ∀ i, ChainEntries (n i) (d i) (t i) → ℤ → ℤ :=
      fun i j k => if k ∈ s i j then c i j k else 0
    (∀ i j (m : ℕ), dyadicTrunc (s i j) (c₀ i j) m = dyadicTrunc (s i j) (c i j) m) ∧
    (∀ i j, (∑ k ∈ s i j, (c₀ i j k : ℝ) * (2 : ℝ) ^ k) =
      ∑ k ∈ s i j, (c i j k : ℝ) * (2 : ℝ) ^ k) ∧
    (∀ i j, (∑ k ∈ s i j, |(c₀ i j k : ℝ)|) = ∑ k ∈ s i j, |(c i j k : ℝ)|) ∧
    ((fun i j => dyadicTrunc (s i j) (c₀ i j) (b i)) =
      (fun i j => dyadicTrunc (s i j) (c i j) (b i))) ∧
    ((∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i (streamEntries (n i) (d i) (t i) j),
      (c i (streamEntries (n i) (d i) (t i) j) k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i) ↔ (∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i (streamEntries (n i) (d i) (t i) j),
      (c₀ i (streamEntries (n i) (d i) (t i) j) k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i)) ∧
    ((∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i (streamEntries (n i) (d i) (t i) j), |(c i (streamEntries (n i) (d i) (t i) j) k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350))) ↔ (∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i (streamEntries (n i) (d i) (t i) j), |(c₀ i (streamEntries (n i) (d i) (t i) j) k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350)))) := by
  intro n d t b U δ η Z s c c₀
  have onSupport (i : ℕ) (j : ChainEntries (n i) (d i) (t i)) (k : ℤ)
      (hk : k ∈ s i j) : c₀ i j k = c i j k := by
    exact if_pos hk
  have truncEq (i : ℕ) (j : ChainEntries (n i) (d i) (t i)) (m : ℕ) :
      dyadicTrunc (s i j) (c₀ i j) m = dyadicTrunc (s i j) (c i j) m := by
    unfold dyadicTrunc
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [onSupport i j k (Finset.mem_filter.mp hk).1]
  have valueEq (i : ℕ) (j : ChainEntries (n i) (d i) (t i)) :
      (∑ k ∈ s i j, (c₀ i j k : ℝ) * (2 : ℝ) ^ k) =
        ∑ k ∈ s i j, (c i j k : ℝ) * (2 : ℝ) ^ k := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [onSupport i j k hk]
  have absEq (i : ℕ) (j : ChainEntries (n i) (d i) (t i)) :
      (∑ k ∈ s i j, |(c₀ i j k : ℝ)|) = ∑ k ∈ s i j, |(c i j k : ℝ)| := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [onSupport i j k hk]
  refine ⟨truncEq, valueEq, absEq, ?_, ?_, ?_⟩
  · funext i j
    exact truncEq i j (b i)
  · simp only [valueEq]
  · simp only [absEq]

end Q484.Spectral
