import Q484.HeightFull.N6Plane
import Q484.Perimeter.FlatLaw

open Q484.Spectral Q484.HeightFull
open scoped Classical

theorem Q484.HeightFull.n1SameTargetCost : ∀ (F : Q484.HeightFull.N6Plane),
  (Q484.Tensor.probeEuclideanTarget F.target.cost).ordinary ∧
  (∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ), V ≠ 0 → F.target.cost S p D V = F.cost S p D V) ∧
  ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → ℝ × ℝ), Function.Injective p →
    F.target.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (Q484.Spectral.fullDiagonal Set.univ (ZMod 2)) = Q484.Tensor.δ (Set.range p) ∧
    F.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (Q484.Spectral.fullDiagonal Set.univ (ZMod 2)) = Q484.Tensor.δ (Set.range p) := by
  intro F
  have h : 0 < cartesianLength (0,0) (1,0) := by norm_num [cartesianLength]
  have ord : F.target.ordinary := F.data.ordinary (positivePlacementSystems F.data
    (show F.target.Y from ((0,0) : ℝ × ℝ)) (show F.target.Y from ((1,0) : ℝ × ℝ)) h)
  refine ⟨ord, ?_, ?_⟩
  · intro S _ p D _ V hv
    simp only [N6Plane.target, if_neg hv]
  · intro S _ _ p hp
    have price := Q484.Perimeter.ordinary_flat_law F.target.cost ord S p hp
    refine ⟨price, ?_⟩
    simpa only [N6Plane.target, if_neg (fullDiagonal_ne_zero (Set.univ : Set S) (ZMod 2))] using price
