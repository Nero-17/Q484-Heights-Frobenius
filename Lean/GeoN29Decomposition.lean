import Mathlib

namespace Q484.Height.GeoN29

theorem decomposition {E D : Type} [Field E] [DivisionRing D] [Algebra ℚ E] [Algebra ℚ D]
    (dimE : Module.finrank ℚ E = 2) (dimD : Module.finrank ℚ D = 4)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (nontriv : σ ≠ RingEquiv.refl E)
    (j : D) (hj : j ≠ 0) (swap : ∀ x, j * ι x = ι (σ x) * j) :
    ∀ d : D, ∃ x y : E, d = ι x + ι y * j := by
  letI : FiniteDimensional ℚ E := FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℚ E)
  letI : FiniteDimensional ℚ D := FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℚ D)
  let f : (E × E) →ₗ[ℚ] D :=
    { toFun := fun p => ι p.1 + ι p.2 * j
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
        ac_rfl
      map_smul' := by
        intro r p
        change ι (r • p.1) + ι (r • p.2) * j = r • (ι p.1 + ι p.2 * j)
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes, mul_add, mul_assoc] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,y⟩ eq
    change ι x + ι y * j = 0 at eq
    have comm (s t : E) : ι s * ι t = ι t * ι s := by
      rw [← map_mul, mul_comm, map_mul]
    have hy : y = 0 := by
      by_contra h
      have iy : ι y ≠ 0 := fun hz => h (ι.injective (hz.trans (map_zero ι).symm))
      apply nontriv
      ext t
      apply ι.injective
      change ι (σ t) = ι t
      apply mul_right_cancel₀ hj
      apply mul_left_cancel₀ iy
      have he : (ι x + ι y * j) * ι t = ι t * (ι x + ι y * j) := by
        rw [eq, zero_mul, mul_zero]
      rw [add_mul, mul_add, comm t x, ← mul_assoc (ι t) (ι y) j, comm t y, mul_assoc (ι y) j, swap t,
        mul_assoc (ι y) (ι t)] at he
      exact add_left_cancel he
    subst y
    rw [map_zero, zero_mul, add_zero] at eq
    have hx := ι.injective (eq.trans (map_zero ι).symm)
    subst x
    rfl
  have dims : Module.finrank ℚ (E × E) = Module.finrank ℚ D := by
    rw [Module.finrank_prod, dimE, dimD]
  intro d
  obtain ⟨⟨x,y⟩,eq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj d
  exact ⟨x,y,eq.symm⟩

end Q484.Height.GeoN29
