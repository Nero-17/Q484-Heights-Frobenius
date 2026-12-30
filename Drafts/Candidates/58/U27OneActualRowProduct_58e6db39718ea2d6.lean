import Q484.Unnumbered.AppASubIndexActualN6
import U27OneQuotientReduction

open Q484.Tensor Q484.Stopping Q484.MovingCompare Module
open scoped Classical

theorem Q484.Tensor.u27OneActualRowProduct : (open Q484.Tensor Q484.Stopping Q484.MovingCompare Module in open scoped Classical in
(∀ {n N : ℕ} [NeZero N]
  (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ))
  (b : Basis (Fin n) ℤ (lattice W))
  (T : AddSubgroup (lattice W)) (t : Basis (Fin n) ℤ T)
  (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N)),
  let f := (reduceIntegral N).comp (lattice W).toAddSubgroup.subtype
  (S ⊔ f.range).index = 1 →
  ∃ reduce : (lattice W ⧸ T) →+ ((Fin 3 × Fin 3 → ZMod N) ⧸ (S ⊔ T.map f)),
    (∀ x : lattice W, reduce (QuotientAddGroup.mk' T x) =
      QuotientAddGroup.mk' (S ⊔ T.map f) (f x)) ∧
    Function.Surjective reduce ∧
    (T.index : ℝ) ≤ ∏ j, Real.sqrt (∑ k : Fin 3 × Fin 3, ((t j).val.val k : ℝ)^2))) := by
  intro n N _ W b T t S f hs
  obtain ⟨reduce, hreduce, hsurj⟩ := Q484.Height.u27OneQuotientReduction f T S
  refine ⟨reduce, hreduce, hsurj hs, ?_⟩
  let x := (lattice W).subtype
  obtain ⟨e, he⟩ := integralForm_column_basis (fun i => x (t i)) (appASubBasisN6 W T t)
  let M := Matrix.of fun i j => x (t i) (e j)
  have hm : M.det ≠ 0 := by
    intro hz
    apply he
    change ((Int.castRingHom ℂ).mapMatrix M).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  let g := LinearMap.pi (fun j => (LinearMap.proj (R := ℤ) (e j)).comp x)
  let A := (Pi.basisFun ℤ (Fin n)).det.compLinearMap g
  have ha : M.det = A b * b.det (fun i => (t i : lattice W)) := by
    have eq := congrArg (fun u => u (fun i => (t i : lattice W))) (A.eq_smul_basis_det b)
    unfold A at eq ⊢
    rw [Pi.basisFun_det] at eq ⊢
    exact eq
  have hd : T.index ∣ M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det b T t, ha, Int.natAbs_mul]
    exact dvd_mul_left _ _
  refine le_trans (b := (M.det.natAbs : ℝ))
    (by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd) ?_
  let u := EuclideanSpace.basisFun (Fin n) ℝ
  let v := fun j => u.repr.symm (WithLp.toLp 2 (fun i => (M j i : ℝ)))
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by
    simpa using Module.finrank_eq_card_basis u.toBasis⟩
  have hv := u.toBasis.orientation.abs_volumeForm_apply_le v
  rw [u.toBasis.orientation.volumeForm_robust' u] at hv
  have hdet : (Matrix.of fun i j => u.repr (v j) i) =
      (Int.castRingHom ℝ).mapMatrix M.transpose := by
    ext i j
    simp only [Matrix.of_apply, v, LinearIsometryEquiv.apply_symm_apply]
    rfl
  change |(Matrix.of fun i j => u.repr (v j) i).det| ≤ _ at hv
  rw [hdet, ← RingHom.map_det, Matrix.det_transpose] at hv
  refine le_trans (b := ∏ j, ‖v j‖) (by simpa using hv) ?_
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg (v j)) ?_
  intro j _
  rw [← u.repr.norm_map, EuclideanSpace.norm_eq]
  simp only [v, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_sqrt
  change (∑ i, ((t j).val.val (e i) : ℝ)^2) ≤ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image e))
    (f := fun k => ((t j).val.val k : ℝ)^2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image e.injective.injOn] at hsum
  exact hsum
