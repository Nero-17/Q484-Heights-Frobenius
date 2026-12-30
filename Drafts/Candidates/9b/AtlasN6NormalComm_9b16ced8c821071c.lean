import JMapBridgeN6AtlasNormalCurvature
import JMapBridgeN6AtlasCommutator

namespace Q484.PackSeven
open Filter Topology Q484.Projection
open scoped ContDiff InnerProductSpace

theorem atlasN6NormalComm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {α I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℝ E]
    (D A : I → E →ₗ[ℝ] E) (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (hΩ : ∀ k, IsOpen (Ω k))
    (sep : ∀ u, (∀ k x, x ∈ Ω k → F k u x = 0) → u = 0)
    (a : α → V → ℝ) (M : ℕ) (w : α → I → V) (K₀ : ℝ)
    (ha : ∀ k x, x ∈ Ω k → 0 < a k x)
    (hs : ∀ k x, x ∈ Ω k → ContDiffAt ℝ 2 (a k) x)
    (hu : ∀ k u x, x ∈ Ω k → ContDiffAt ℝ 2 (F k u) x)
    (hw : ∀ k, Orthonormal ℂ (w k))
    (pot : ∀ k x, x ∈ Ω k → ∃ (z : V) (b : ℝ) (f : V → ℂ),
      AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
        n6FramePotential (a k) y = K₀ * ‖y-z‖^2 + b + (f y).re)
    (coordD : ∀ k i u x, x ∈ Ω k → F k (D i u) x = n6Dbar (F k u) x (w k i))
    (coordA : ∀ k i v x, x ∈ Ω k → F k (A i v) x =
      n6BKAdj (n6FramePotential (fun y => a k y ^ M)) (w k i) (F k v) x) :
    let H := fun j i : I => (M : ℝ) * (if j = i then K₀ else 0)
    (∀ j i (u : E), D j (A i u) = A i (D j u) + H j i • u) ∧
    (∀ i, K₀ * (M : ℝ) + ∑ j ∈ Finset.univ.erase i, |H j i| ≤ H i i) := by
  have normal := n6AtlasNormalCurvature Ω a w K₀ ha hs hw pot
  refine n6AtlasCommutator D A F Ω sep a M w (fun j i => if j = i then K₀ else 0)
    K₀ ha hs hu ?_ ?_ normal.1 normal.2
  · intro k i u x hx
    filter_upwards [(hΩ k).mem_nhds hx] with y hy
    exact coordD k i u y hy
  · intro k i u x hx
    filter_upwards [(hΩ k).mem_nhds hx] with y hy
    exact coordA k i u y hy

#print axioms atlasN6NormalComm
end Q484.PackSeven
