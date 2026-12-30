import Mathlib

theorem Q484.Crystal.n22GlobalLongIntegralChange :
∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
  ∃ (M : ℕ) (hM : 0 < M) (a : WeierstrassCurve.VariableChange K),
    a = ⟨(Units.mk0 (M : K) (Nat.cast_ne_zero.mpr hM.ne'))⁻¹, 0, 0, 0⟩ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let T := a.map (algebraMap K F) • W.baseChange F
      IsIntegral ℤ T.a₁ ∧ IsIntegral ℤ T.a₂ ∧ IsIntegral ℤ T.a₃ ∧
      IsIntegral ℤ T.a₄ ∧ IsIntegral ℤ T.a₆ := by
  classical
  intro K _ _ W
  let _ : Algebra.IsAlgebraic ℤ K :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)⟩
  let S : Finset K := {W.a₁, W.a₂, W.a₃, W.a₄, W.a₆}
  obtain ⟨m, hm, clear⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ S
  have hM := Int.natAbs_pos.mpr hm
  let a : WeierstrassCurve.VariableChange K :=
    ⟨(Units.mk0 (m.natAbs : K) (Nat.cast_ne_zero.mpr hM.ne'))⁻¹, 0, 0, 0⟩
  refine ⟨m.natAbs, hM, a, rfl, ?_⟩
  intro F _ _ _
  have scale (z : K) (hz : z ∈ S) (n : ℕ) :
      IsIntegral ℤ (algebraMap K F ((m.natAbs : K)^(n+1) * z)) := by
    have hi : IsIntegral ℤ (m.sign • (m • z)) := (clear z hz).smul _
    rw [← mul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at hi
    have hnat : IsIntegral ℤ (m.natAbs : K) := by
      simpa only [map_natCast] using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (m.natAbs : ℤ)))
    rw [pow_succ, mul_assoc]
    exact IsIntegral.map (algebraMap K F).toIntAlgHom ((hnat.pow n).mul hi)
  dsimp only
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_variableChange]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [WeierstrassCurve.map, WeierstrassCurve.variableChange_def, a] using scale W.a₁ (by simp [S]) 0
  · simpa [WeierstrassCurve.map, WeierstrassCurve.variableChange_def, a] using scale W.a₂ (by simp [S]) 1
  · simpa [WeierstrassCurve.map, WeierstrassCurve.variableChange_def, a] using scale W.a₃ (by simp [S]) 2
  · simpa [WeierstrassCurve.map, WeierstrassCurve.variableChange_def, a] using scale W.a₄ (by simp [S]) 3
  · simpa [WeierstrassCurve.map, WeierstrassCurve.variableChange_def, a] using scale W.a₆ (by simp [S]) 5
