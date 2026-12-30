import Q484.Boundary25.Flux

namespace Q484.Spectral

theorem atlasATGSitePrice : ∀ (S : Finset (ℝ × ℝ)) (I : Type) [Fintype I]
    (site : I → ↥S) (D : I → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) (M : ℝ) (T U : ImageTarget)
    (e : T.Y → U.Y) (y : I → T.Y) (q : ↥S → U.Y),
    (∀ W ∈ n6CompleteTargets, ∀ f : ↥S → W.Y,
      (∀ a b, W.dist (f a) (f b) ≤ cartesianLength a.val b.val) →
      W.cost I (f ∘ site) D V ≤ M) →
    U ∈ n6CompleteTargets →
    (∀ a b, U.dist (q a) (q b) ≤ cartesianLength a.val b.val) →
    q ∘ site = e ∘ y → V ≠ 0 →
    (∀ (J : Type) [Fintype J] (p : J → T.Y) (E : J → Type) [∀ j, Fintype (E j)]
      (Z : (∀ j, E j) → ℂ), Z ≠ 0 → U.cost J (e ∘ p) E Z = T.cost J p E Z) →
    T.cost I y D V ≤ M := by
  intro S I fi site D fd V M T U e y q price hu hq hsite hv preserves
  have bound := price U hu q hq
  rw [hsite, preserves I y D V hv] at bound
  exact bound

end Q484.Spectral
