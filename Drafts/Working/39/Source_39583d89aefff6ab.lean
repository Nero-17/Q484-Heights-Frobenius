import Q484.Mixed.SchemeRemond

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

theorem bench17_B12 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} (E : VectorExtension A) (T : Type) [Fintype T] [AlgebraicGeometry.IsIntegral A.variety.left]
    (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ =>
      (n • A.extend K (E.project (fieldSource K) R.1)).toMul.left (⊥ : PrimeSpectrum K)))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K) ^ z i) = 1 → z = 0)
    (cd : ∃ c : ℕ, 0 < c ∧ SchemeRemond E T R c Ω) :
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ q : productPoints A T Ω,
      N • q = extendMarked A T (E.project (fieldSource K) R.1, R.2) →
      ∀ t : productPoints A T Ω, N • t = 0 →
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
        act A T σ q = q + c • t := by

  obtain ⟨c, hc, hs⟩ := cd
  refine ⟨c, hc, ?_⟩
  intro N hN q hq t ht
  apply hs N hN.ne' q hq t ht
  intro f hf
  rw [← f.blocks_eval Ω t]
  apply kernel_intersection (A.extend K (E.project (fieldSource K) R.1))
    R.2.toMul dense hind f.blocks _ t
  rw [f.blocks_eval]
  exact hf
end Q484.Mixed
