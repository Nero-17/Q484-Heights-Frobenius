import JATGAppHull
import Q484.Perimeter.Expansion

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral
noncomputable section

def boundarySites51 (p : ℕ → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  p '' (↑(Finset.range (n+1)) : Set ℕ)

/-- Alternating endpoints in the boundary order have intersecting diagonals. -/
def boundaryOrder51 (p : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ i j k l : ℕ, i < j → j < k → k < l → l ≤ n →
    (segment ℝ (p i) (p k) ∩ segment ℝ (p j) (p l)).Nonempty

def closedSum51 (d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, d (p i) (p (i+1))) + d (p n) (p 0)
