import Q484.ChartPhysical.DivisionGridBox

theorem Q484.Mixed.n4PhysicalBadPull :
open Q484.FourierCut Q484.ChartPhysical Q484.Mixed Q484.Smooth Q484.Arch in
open scoped Classical in
∀ {A : Type} [Fintype A] [DecidableEq A] {d N R : ℕ} [NeZero N]
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s perm : Equiv.Perm A)
    (flat : A → Fin d → Fin N) (chart cut : Finset A)
    (region : Set (Fin d → ℝ)) (η : ℝ),
    0 < R →
    (∀ z, flat (perm (s (e z))) = residuePoint (g.val.mulVec z.toAdd)) →
    chart.card * R^40 ≤ Fintype.card A →
    cut.card * R^40 ≤ Fintype.card A →
    (∀ y ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat y)) regionᶜ) →
    let bad := chart.map (e.trans s).symm.toEmbedding ∪
      cut.map ((e.trans s).trans perm).symm.toEmbedding
    bad.card * R^31 ≤ 2 * Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    ∀ z ∉ bad, s (e z) ∉ chart ∧ perm (s (e z)) ∉ cut ∧
      gridPoint (flat (perm (s (e z)))) = gridPoint (residuePoint (g.val.mulVec z.toAdd)) ∧
      3 * η ≤ Metric.infDist (gridPoint (residuePoint (g.val.mulVec z.toAdd))) regionᶜ := by
  intro A _ _ d N R _ g e s perm flat chart cut region η hr hp hc ht htube bad
  constructor
  · have hh : bad.card ≤ chart.card + cut.card := by
      refine (Finset.card_union_le _ _).trans ?_
      simp only [Finset.card_map, le_refl]
    refine (Nat.mul_le_mul hh (Nat.pow_le_pow_right hr (by decide : 31 ≤ 40))).trans ?_
    rw [Nat.add_mul, two_mul, Fintype.card_congr e]
    exact Nat.add_le_add hc ht
  · intro z hz
    have hy : s (e z) ∉ chart := by
      intro h
      exact hz (Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨_, h, (e.trans s).symm_apply_apply z⟩))
    have hcut : perm (s (e z)) ∉ cut := by
      intro h
      exact hz (Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨_, h, ((e.trans s).trans perm).symm_apply_apply z⟩))
    refine ⟨hy, hcut, congrArg Q484.FourierCut.gridPoint (hp z), ?_⟩
    rw [← hp z]
    exact htube _ hcut
