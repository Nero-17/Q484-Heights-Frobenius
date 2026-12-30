import Mathlib

theorem Q484.Local.n9SmallChartDimensionLower :
∀ {R : Type} [CommRing R] [IsNoetherianRing R] {E : Type} [TopologicalSpace E]
    (d : ℕ) (r : R) (p : Ideal R) [p.IsPrime] (hr : r ∈ p)
    (hp : (d : WithBot ENat) + 1 ≤ (p.height : WithBot ENat))
    (ι : PrimeSpectrum (R ⧸ Ideal.span ({r} : Set R)) → E)
    (hι : Topology.IsInducing ι),
    (d : WithBot ENat) ≤ topologicalKrullDim E := by
  intro R _ _ E _ d r p _ hr hp ι hι
  have hdim : (d : WithBot ENat) ≤ ringKrullDim (R ⧸ Ideal.span ({r} : Set R)) :=
    ENat.WithBot.add_le_add_one_right_iff.mp
      (hp.trans (Ideal.height_le_ringKrullDim_quotient_add_one hr))
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hdim
  exact hdim.trans hι.topologicalKrullDim_le
