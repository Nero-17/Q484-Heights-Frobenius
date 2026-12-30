import Mathlib

theorem Q484.Local.n9CartierGermRegular : ∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} (g : X.presheaf.obj (Opposite.op U)) (hg : g ≠ 0)
    (x : X) (hx : x ∈ U),
    let S := ↥(X.presheaf.stalk x)
    let a : S := (X.presheaf.germ U x hx).hom g
    a ≠ 0 ∧ Function.Injective (fun z : S => z * a) ∧
      ∀ b : S, Ideal.span ({b} : Set S) = Ideal.span ({a} : Set S) ↔
        ∃! v : Sˣ, b = (v : S) * a := by
  intro X inst U g hg x hx
  let S := ↥(X.presheaf.stalk x)
  let a : S := (X.presheaf.germ U x hx).hom g
  have ha : a ≠ 0 := by
    intro h
    apply hg
    apply AlgebraicGeometry.germ_injective_of_isIntegral X x hx
    exact h.trans (X.presheaf.germ U x hx).hom.map_zero.symm
  have hc : Function.Injective (fun z : S => z * a) := by
    intro r s h
    exact mul_right_cancel₀ ha h
  refine ⟨ha, hc, ?_⟩
  intro b
  constructor
  · intro he
    have hb : b ∈ Ideal.span ({a} : Set S) := he ▸ (Ideal.subset_span (Set.mem_singleton b) : b ∈ Ideal.span ({b} : Set S))
    have hab : a ∈ Ideal.span ({b} : Set S) := by
      rw [he]
      exact Ideal.subset_span (Set.mem_singleton a)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hab
    have hrs : r * s = 1 := by
      apply hc
      change r * s * a = 1 * a
      calc
        _ = (a * r) * s := by ac_rfl
        _ = a := by rw [← hr, ← hs]
        _ = 1 * a := (one_mul a).symm
    refine ⟨⟨r, s, hrs, (mul_comm s r).trans hrs⟩, hr.trans (mul_comm a r), ?_⟩
    intro w hw
    apply Units.ext
    exact hc (hw.symm.trans (hr.trans (mul_comm a r)))
  · rintro ⟨v, hv, _⟩
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact Ideal.mem_span_singleton.mpr ⟨↑v, hv.trans (mul_comm _ _)⟩
    · apply Ideal.span_le.mpr
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      apply Ideal.mem_span_singleton.mpr
      refine ⟨↑(v⁻¹), ?_⟩
      rw [hv, mul_comm (v : S) a, mul_assoc, v.val_inv, mul_one]
