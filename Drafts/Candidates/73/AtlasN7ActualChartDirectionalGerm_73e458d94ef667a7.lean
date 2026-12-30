import Q484.FourierCut.ActualChart
import Q484.Readout.TranslatedChart
import Q484.FourierCut.GridLift
namespace Q484.FourierCut
open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Main Q484.FourierCut
open scoped CategoryTheory.MonObj Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem n7ActualChartDirectionalGerm :
∀ {Idx σ K : Type} [Fintype Idx] [Fintype σ] [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n k N : ℕ} [NeZero N]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (C : Idx → RegularChart E.total E.origin σ) (b : Idx → fieldRows E.total ℂ)
    (r : Idx → Fin k) (j : Idx → Option (Fin n))
    (p : Fin k → FullGrid (Fin n) N) (h : complexExponential E exp)
    (hp : ∀ i, (b i + exp (t.symm (gridLog e t u (p (r i)) (j i)))).toMul.left
      (⊥ : PrimeSpectrum ℂ) ∈ (C i).U)
    (v : Fin (Fintype.card (Fin k × Letter (Fin n))) →
      Fin (Fintype.card (Fin k × Letter (Fin n))) → ℂ),
    ∀ᶠ z in 𝓝 (0 : Fin (Fintype.card (Fin k × Letter (Fin n))) → ℂ),
      ∀ i : Idx × σ,
        let y := b i.1 + exp (t.symm (gridLog e t u (p (r i.1)) (j i.1))) +
          exp (t.symm (gridComplexLift e t u (r i.1) (j i.1) (∑ a, z a • v a)))
        ∃ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (C i.1).U,
          actualChart (E := E) exp e t u C b r j
            ((fun l => (gridPoint (fullGridFlatten (Fin n) N k p) l : ℂ)) + ∑ a, z a • v a) i =
          (C i.1).eval y.toMul hy i.2 := by
  intro Idx σ K _ _ _ _ A E n k N _ exp e t u C b r j p h hp v
  apply Filter.eventually_all.mpr
  intro i
  obtain ⟨_, _, he⟩ := Q484.Readout.translatedChart (E := E) h t (C i.1)
    (b i.1 + exp (t.symm (gridLog e t u (p (r i.1)) (j i.1)))) (hp i.1) i.2
  have ht : Tendsto (fun z : Fin (Fintype.card (Fin k × Letter (Fin n))) → ℂ =>
      gridComplexLift e t u (r i.1) (j i.1) (∑ a, z a • v a)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : Fin (Fintype.card (Fin k × Letter (Fin n))) → ℂ =>
        gridComplexLift e t u (r i.1) (j i.1) (∑ a, z a • v a)) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually he] with z hz
  obtain ⟨hy, _⟩ := hz
  refine ⟨hy, ?_⟩
  simp only [actualChart, chartCoordinates, map_add, gridComplexLift_gridPoint,
    ← add_assoc, dite_eq_left hy]

end Q484.FourierCut
