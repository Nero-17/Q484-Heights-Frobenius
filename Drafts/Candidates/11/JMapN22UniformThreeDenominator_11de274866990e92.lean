import JMapN22LocalBound
import JMapN22FixedError
import JMapN22LocalJoinActual
open NumberField Q484.Crystal
open scoped NumberField
set_option maxHeartbeats 3600000

theorem Q484.n22UniformThreeDenominator :
∀ (K : Type) [Field K] [NumberField K] (M P : ℕ) (d : ℝ)
    (_ : 0 < M) (_ : 0 < P) (_ : 0 ≤ d)
    (c : NumberField.FinitePlace K → ℝ)
    (_ : {v | 1 < c v}.Finite),
  ∃ B k : ℕ, 0 < B ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (v : NumberField.FinitePlace K) (w : NumberField.FinitePlace F)
      [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal]
      (N : ℕ) (_ : 0 < N) (X : F) (coord : Fin 3 → F) (x : ℝ),
    let t : ℝ := ((w.maximalIdeal.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
      w.maximalIdeal.asIdeal.inertiaDeg (NumberField.RingOfIntegers K) : ℕ) : ℝ)
    let L := fun b : ℕ => Real.log ((v (b : K))⁻¹)
    (x ≤ 1 ∨ ∃ u : ℝ, 0 < u ∧ v (N : K) * u ≤ u ^ 2 ∧ x = (u⁻¹) ^ 2) →
    (w X) ^ t⁻¹ ≤ max x (c v) →
    (∀ j, Real.log (max 1 ((w (coord j)) ^ t⁻¹)) ≤
      ((1+d)*L M + 2*d*L P) + (6*d)*(L N + Real.log (max 1 ((w X) ^ t⁻¹))/2)) →
    ∀ j, w (((B * N^k : ℕ) : F) * coord j) ≤ 1 := by
  classical
  intro K _ _ M P d hM hP hd c hfin
  let err := fun v : FinitePlace K =>
    (1+d)*Real.log ((v (M : K))⁻¹) + 2*d*Real.log ((v (P : K))⁻¹)
  have h1 : {v : FinitePlace K | v (M : K) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hM.ne' : (M : K) ≠ 0)
  have h2 : {v : FinitePlace K | v (P : K) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hP.ne' : (P : K) ≠ 0)
  let S := (hfin.union (h1.union h2)).toFinset
  have outside (v : FinitePlace K) (hv : v ∉ S) : err v ≤ 0 ∧ c v ≤ 1 := by
    have hn : ¬ (1 < c v ∨ v (M : K) ≠ 1 ∨ v (P : K) ≠ 1) :=
      fun h => hv ((hfin.union (h1.union h2)).mem_toFinset.mpr h)
    push Not at hn
    exact ⟨by simp [err, hn.2.1, hn.2.2], hn.1⟩
  obtain ⟨b,hb⟩ := n22FixedError K err c (6*d) S outside
  let major := fun (N : ℕ) (v : FinitePlace K) (_ : Unit) (_ : Fin 3) =>
    max 0 (Real.log (v (b : K))) + 2 * (6*d) * (-Real.log (v (N : K)))
  obtain ⟨B,k,hB,hmajor⟩ := n22LocalJoinActual K Unit (fun _ => b) (2 * (6*d))
    (fun _ => Unit) major (by intros; simp [major])
  refine ⟨B,k,hB,?_⟩
  intro F _ _ _ v w _ N hN X coord x t L disk translate row j
  have hn : 0 < v (N : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hu : v (N : K) ≤ 1 := by
    have h := FinitePlace.norm_le_one K v.maximalIdeal (N : NumberField.RingOfIntegers K)
    rw [map_natCast, FinitePlace.norm_embedding_eq] at h
    exact h
  have hrow := n22LongModelRow (v (N : K)) x ((w X)^t⁻¹) (c v) (6*d) (err v)
    (fun i => Real.log (max 1 ((w (coord i))^t⁻¹))) hn hu (by positivity)
    disk translate row j
  have hlog := (hrow.trans (hb v (v (N : K)))).trans ((hmajor N hN v).1 () j)
  have hpos : 0 < v ((B*N^k : ℕ) : K) :=
    FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.mul_pos hB (pow_pos hN k)).ne')
  have hsmall : (w (coord j))^t⁻¹ ≤ (v ((B*N^k : ℕ) : K))⁻¹ := by
    apply (le_max_right (1 : ℝ) _).trans
    apply (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _)) (inv_pos.mpr hpos)).mp
    rw [Real.log_inv]
    exact hlog
  have ht : 0 < t := by
    dsimp only [t]
    exact_mod_cast Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
      (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
  have hden : w ((B*N^k : ℕ) : F) = (v ((B*N^k : ℕ) : K)) ^ t := by
    have H := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      v.maximalIdeal w.maximalIdeal ((B*N^k : ℕ) : K)
    have hw : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
      FinitePlace.mk_maximalIdeal w
    have hv : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v :=
      FinitePlace.mk_maximalIdeal v
    rw [hw, hv, map_natCast] at H
    dsimp only [t]
    rw [Real.rpow_natCast]
    exact H
  rw [map_mul, hden]
  have hc := Real.rpow_le_rpow (Real.rpow_nonneg (NonnegHomClass.apply_nonneg w (coord j)) _) hsmall ht.le
  rw [← Real.rpow_mul (NonnegHomClass.apply_nonneg w (coord j)), inv_mul_cancel₀ ht.ne',
    Real.rpow_one, Real.inv_rpow hpos.le] at hc
  exact (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hpos.le _)).trans
    (mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos t).ne').le

#print axioms Q484.n22UniformThreeDenominator
