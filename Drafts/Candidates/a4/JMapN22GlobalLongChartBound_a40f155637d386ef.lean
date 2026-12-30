import Mathlib
import JMapN22TorsionProjectionChart
import JMapN22GlobalLongPivotIntegral

open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Crystal
open scoped CategoryTheory.MonObj NumberField
set_option maxHeartbeats 3200000

theorem Q484.HeightFull.n22GlobalLongChartBound :
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull in
open scoped CategoryTheory.MonObj in
∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
  ∃ D : ℕ, 0 < D ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      [(W.baseChange F).IsElliptic] (A : AbelianVariety K) (E : VectorExtension A)
      (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
      (u : A.pointsOver F ≃+ (W.baseChange F).toAffine.Point) (_ : VectorCubicRep e u)
      (N : ℕ) (_ : 0 < N) (Y : E.ambientPoints F) (_ : N • Y = 0) (_ : Y ≠ 0),
      let y := E.project (Over.mk (fieldSpecMap K F)) Y
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
        let X := pivotRatios e 2 y hy 0
        IsIntegral ℤ (((D * N : ℕ) : F)^2 * X) ∧
        ∀ (v : FinitePlace K) (w : FinitePlace F)
          [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal],
          let t : ℝ := ((w.maximalIdeal.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
            w.maximalIdeal.asIdeal.inertiaDeg (NumberField.RingOfIntegers K) : ℕ) : ℝ)
          (w X) ^ t⁻¹ ≤ (v ((D * N : ℕ) : K))⁻¹ ^ 2 := by
  intro K _ _ W
  obtain ⟨D, hD, hbound⟩ := n22GlobalLongPivotIntegral K W
  refine ⟨D, hD, ?_⟩
  intro F _ _ _ _ _ A E e _ u rep N hn Y ht nz y
  obtain ⟨hy0, _, _, _, hy, _⟩ :=
    n22TorsionProjectionChart K F A E e (W.baseChange F).toAffine u rep N hn Y ht nz
  refine ⟨hy, ?_⟩
  intro X
  have hne : u y ≠ 0 := fun h => hy0 (u.injective (h.trans (map_zero u).symm))
  have hkill : N • u y = 0 := by
    rw [← map_nsmul]
    dsimp only [y]
    rw [← map_nsmul, ht, map_zero, map_zero]
  have hx : X = affineCoords (W.baseChange F).toAffine (u y) false := by
    cases he : u y with
    | zero => exact (hne he).elim
    | some x z h =>
      obtain ⟨_, hx, _⟩ := (vectorCubicRepChart e u rep).1 y x z h he
      exact hx
  have hi : IsIntegral ℤ (((D * N : ℕ) : F)^2 * X) := by
    rw [hx]
    exact hbound F N hn (u y) hne hkill
  refine ⟨hi, ?_⟩
  intro v w _ t
  have hiw : w (((D * N : ℕ) : F)^2 * X) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F w.maximalIdeal (⟨_, hi⟩ : 𝓞 F)
  rw [map_mul, map_pow] at hiw
  have hnw : 0 < w ((D * N : ℕ) : F) := by
    exact lt_of_le_of_ne (NonnegHomClass.apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr (Nat.cast_ne_zero.mpr (Nat.mul_pos hD hn).ne')))
  have hX : w X ≤ (w ((D * N : ℕ) : F))⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hnw 2), mul_comm]
    exact hiw
  have ht0 : 0 < t := by
    dsimp only [t]
    exact_mod_cast Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
      (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
  have H := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    v.maximalIdeal w.maximalIdeal ((D * N : ℕ) : K)
  have hw : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
    FinitePlace.mk_maximalIdeal w
  have hv : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v :=
    FinitePlace.mk_maximalIdeal v
  rw [hw, hv, map_natCast] at H
  refine (Real.rpow_le_rpow (NonnegHomClass.apply_nonneg w X) hX (inv_pos.mpr ht0).le).trans_eq ?_
  rw [H, ← inv_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  rw [← Real.rpow_natCast ((v ((D * N : ℕ) : K))⁻¹ ^ 2), ← Real.rpow_mul (sq_nonneg _),
    mul_inv_cancel₀ ht0.ne', Real.rpow_one]

