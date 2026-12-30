import Mathlib
import Q484.Crystal.TraceChangePoint

theorem Q484.Crystal.n22ChangedPivotDenominator :
  ∀ (K : Type) [Field K] [NumberField K] (a : WeierstrassCurve.VariableChange K),
  ∃ D : ℕ, 0 < D ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (N : ℕ) (X : F),
      IsIntegral ℤ ((N : F)^2 * Q484.Crystal.traceChangeX (a.map (algebraMap K F)) X) →
      IsIntegral ℤ (((D * N : ℕ) : F)^2 * X) := by
  classical
  intro K _ _ a
  let _ : Algebra.IsAlgebraic ℤ K :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)⟩
  obtain ⟨m, hm, clear⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples ℤ ({(a.u : K), a.r} : Finset K)
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  intro F _ _ _ N X h
  have lift (z : K) (hz : z ∈ ({(a.u : K), a.r} : Finset K)) :
      IsIntegral ℤ ((m.natAbs : F) * algebraMap K F z) := by
    have hi : IsIntegral ℤ (m.sign • (m • z)) := (clear z hz).smul _
    rw [← mul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at hi
    simpa only [map_mul, map_natCast, RingHom.toIntAlgHom_coe] using
      (IsIntegral.map (algebraMap K F).toIntAlgHom hi)
  let c := a.map (algebraMap K F)
  have hu : IsIntegral ℤ ((m.natAbs : F) * (c.u : F)) := lift (a.u : K) (by simp)
  have hr : IsIntegral ℤ ((m.natAbs : F) * c.r) := lift a.r (by simp)
  have ht : X = (c.u : F)^2 * Q484.Crystal.traceChangeX c X + c.r := by
    unfold Q484.Crystal.traceChangeX
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul, sub_add_cancel]
  have he : (((m.natAbs * N : ℕ) : F)^2 * X) =
      ((m.natAbs : F) * (c.u : F))^2 * ((N : F)^2 * Q484.Crystal.traceChangeX c X) +
      (m.natAbs : F) * (N : F)^2 * ((m.natAbs : F) * c.r) := by
    rw [Nat.cast_mul]
    calc
      _ = ((m.natAbs : F) * N)^2 *
          ((c.u : F)^2 * Q484.Crystal.traceChangeX c X + c.r) := congrArg _ ht
      _ = _ := by ring
  rw [he]
  exact ((hu.pow 2).mul h).add
    (((isIntegral_natCast m.natAbs).mul ((isIntegral_natCast N).pow 2)).mul hr)
