import Mathlib

namespace Q484.Height.GeoN33

theorem coordinates {E : Type} [Field E] [Algebra ℚ E]
    (dimE : Module.finrank ℚ E = 2) (σ : E ≃+* E) (u : E)
    (hu : u ≠ 0) (hs : σ u = -u) :
    (∃ c : ℚ, c ≠ 0 ∧ u ^ 2 = algebraMap ℚ E c) ∧
    ∀ x : E, ∃ r s : ℚ, x = algebraMap ℚ E r + algebraMap ℚ E s * u := by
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
  obtain ⟨c,hc⟩ := fixed (u * u) (by rw [map_mul, hs, neg_mul_neg])
  refine ⟨⟨c, ?_, by rw [pow_two, hc]⟩, span⟩
  intro hz
  rw [hz, map_zero] at hc
  exact mul_ne_zero hu hu hc.symm

end Q484.Height.GeoN33
