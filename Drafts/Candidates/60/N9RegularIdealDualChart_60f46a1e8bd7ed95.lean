import Mathlib

open scoped Classical

theorem Q484.Local.n9RegularIdealDualChart
    {A : Type} [CommRing A] (a b : A) (v : Aˣ)
    (ha : Function.Injective (fun r : A => r * a)) (hb : b = (v : A) * a) :
    let J := Ideal.span ({a} : Set A)
    let x : ↥J := ⟨a, Ideal.mem_span_singleton_self a⟩
    let y : ↥J := (v : A) • x
    ∃ ei ej : ↥J →ₗ[A] A,
      y.val = b ∧ ei x = 1 ∧ ej y = 1 ∧
      ej = (↑(v⁻¹) : A) • ei ∧
      J.subtype = a • ei ∧ J.subtype = b • ej ∧
      (∀ φ : ↥J →ₗ[A] A, φ = φ x • ei ∧ φ = φ y • ej) := by
  intro J x y
  let m : A →ₗ[A] ↥J := (LinearMap.id : A →ₗ[A] A).smulRight x
  have hm (r : A) : (m r).val = r * a := rfl
  have hbij : Function.Bijective m := by
    constructor
    · intro r s h
      apply ha
      exact congrArg Subtype.val h
    · intro u
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp u.property
      exact ⟨r, Subtype.ext ((hm r).trans hr)⟩
  let E := LinearEquiv.ofBijective m hbij
  let ei := E.symm.toLinearMap
  let ej := (↑(v⁻¹) : A) • ei
  have hei (r : A) : ei (r • x) = r := E.symm_apply_apply r
  have heix : ei x = 1 := by simpa only [one_smul] using hei 1
  have hy : y.val = b := hb.symm
  have hejy : ej y = 1 := by
    change (↑(v⁻¹) : A) * ei ((v : A) • x) = 1
    rw [hei, Units.inv_mul]
  have hdual (φ : ↥J →ₗ[A] A) : φ = φ x • ei ∧ φ = φ y • ej := by
    have h : φ = φ x • ei := by
      apply LinearMap.ext
      intro u
      obtain ⟨r,rfl⟩ := hbij.2 u
      change φ (r • x) = φ x * ei (r • x)
      rw [map_smul, hei, smul_eq_mul, mul_comm]
    refine ⟨h, ?_⟩
    change φ = φ ((v : A) • x) • ((↑(v⁻¹) : A) • ei)
    rw [map_smul, smul_eq_mul, smul_smul, mul_comm (v : A), mul_assoc, Units.mul_inv, mul_one]
    exact h
  refine ⟨ei, ej, hy, heix, hejy, rfl, (hdual J.subtype).1, ?_, hdual⟩
  have he := (hdual J.subtype).2
  change J.subtype = y.val • ej at he
  rw [hy] at he
  exact he
