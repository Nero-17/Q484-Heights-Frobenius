import Mathlib

namespace Q484.Height.GeoN30

theorem swapWitness {E D : Type} [Field E] [DivisionRing D] [Algebra ℚ E] [Algebra ℚ D]
    [Algebra.IsCentral ℚ D] (dimE : Module.finrank ℚ E = 2)
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (u : E) (hu : u ≠ 0) (hs : σ u = -u) :
    ∃ j : D, j ≠ 0 ∧ ∀ x : E, j * ι x = ι (σ x) * j := by
  let _ : FiniteDimensional ℚ E := FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℚ E)
  have fixQ (a : ℚ) : σ (algebraMap ℚ E a) = algebraMap ℚ E a := by
    simp
  have notfix : σ u ≠ u := by
    rw [hs]
    intro h
    have h2 : (2 : E) * u = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h.symm
    have hne : (2 : E) ≠ 0 := by
      have hq : algebraMap ℚ E 2 ≠ 0 := fun he => (by norm_num : (2 : ℚ) ≠ 0) ((algebraMap ℚ E).injective (he.trans (map_zero _).symm))
      simpa using hq
    exact hu ((mul_eq_zero.mp h2).resolve_left hne)
  have irrational (a : ℚ) : algebraMap ℚ E a ≠ u := by
    intro h
    exact notfix (h ▸ fixQ a)
  let f : (ℚ × ℚ) →ₗ[ℚ] E :=
    { toFun := fun p => p.1 • (1 : E) + p.2 • u
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        ac_rfl
      map_smul' := by
        intro r p
        change (r * p.1) • (1 : E) + (r * p.2) • u = r • (p.1 • (1 : E) + p.2 • u)
        simp only [Algebra.smul_def, map_mul, mul_add, mul_assoc] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b⟩ h
    change a • (1 : E) + b • u = 0 at h
    rw [Algebra.smul_def, mul_one, Algebra.smul_def] at h
    have hb : b = 0 := by
      by_contra hn
      apply irrational (-a / b)
      rw [map_div₀, map_neg, div_eq_iff (show algebraMap ℚ E b ≠ 0 from fun he => hn ((algebraMap ℚ E).injective (he.trans (map_zero _).symm)))]
      linear_combination -h
    subst b
    rw [map_zero, zero_mul, add_zero] at h
    have ha := (algebraMap ℚ E).injective (h.trans (map_zero _).symm)
    subst a
    rfl
  have dims : Module.finrank ℚ (ℚ × ℚ) = Module.finrank ℚ E := by
    rw [Module.finrank_prod, Module.finrank_self, dimE]
  have span (x : E) : ∃ a b : ℚ, x = algebraMap ℚ E a + algebraMap ℚ E b * u := by
    obtain ⟨⟨a,b⟩,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj x
    change a • (1 : E) + b • u = x at h
    rw [Algebra.smul_def, mul_one, Algebra.smul_def] at h
    exact ⟨a,b,h.symm⟩
  have fixed (x : E) (hx : σ x = x) : ∃ a : ℚ, algebraMap ℚ E a = x := by
    obtain ⟨a,b,h⟩ := span x
    rw [h, map_add, map_mul, fixQ, fixQ] at hx
    have hb : algebraMap ℚ E b = 0 := by
      by_contra hn
      exact notfix (mul_left_cancel₀ hn (add_left_cancel hx))
    rw [hb, zero_mul, add_zero] at h
    exact ⟨a,h.symm⟩
  have hnc : ∃ y : D, ι u * y ≠ y * ι u := by
    by_contra! h
    have hz : ι u ∈ Subalgebra.center ℚ D := by
      rw [Subalgebra.mem_center_iff]
      intro y
      first | exact h y | exact (h y).symm
    obtain ⟨a,ha⟩ := (Algebra.IsCentral.mem_center_iff ℚ).mp hz
    exact irrational a (ι.injective ((ι.commutes a).trans ha.symm))
  obtain ⟨y,hy⟩ := hnc
  obtain ⟨q,hq⟩ := fixed (u * u) (by rw [map_mul, hs, neg_mul_neg])
  have sq : ι u * ι u = algebraMap ℚ D q := by
    rw [← map_mul, ← hq, ι.commutes]
  let j := ι u * y - y * ι u
  have anti : j * ι u = -(ι u * j) := by
    dsimp [j]
    rw [sub_mul, mul_sub, mul_assoc y, ← mul_assoc (ι u) (ι u), sq,
      Algebra.commutes q y, mul_assoc (ι u) y, neg_sub]
  refine ⟨j, sub_ne_zero.mpr hy, ?_⟩
  intro x
  obtain ⟨a,b,h⟩ := span x
  have ca (r : ℚ) : algebraMap ℚ D r * j = j * algebraMap ℚ D r := Algebra.commutes r j
  rw [h, map_add σ, map_mul σ, fixQ, fixQ, hs, map_add ι, map_add ι,
    map_mul ι, map_mul ι, map_neg, ι.commutes, ι.commutes, mul_add, add_mul,
    ← mul_assoc j, ← ca a, ← ca b, mul_assoc (algebraMap ℚ D b) j, anti,
    mul_assoc (algebraMap ℚ D b) (-ι u), neg_mul]

end Q484.Height.GeoN30
