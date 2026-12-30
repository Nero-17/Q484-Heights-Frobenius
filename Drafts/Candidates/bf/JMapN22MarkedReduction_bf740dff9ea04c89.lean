import Q484.CrystalFull.LiftMarking

theorem Q484.Crystal.n22MarkedReduction :
  ∀ (O : Type*) [CommRing O] [IsLocalRing O]
  (A B : WeierstrassCurve.Affine O) [A.IsElliptic]
  (v : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField O)),
  v • (B.map (IsLocalRing.residue O)) = A.map (IsLocalRing.residue O) →
  ∃ w : WeierstrassCurve.VariableChange O,
    w.map (IsLocalRing.residue O) = v ∧
    A.map (IsLocalRing.residue O) = (w • B).map (IsLocalRing.residue O) ∧
    (w • B).IsElliptic := by
  intro O _ _ A B _ v hv
  obtain ⟨w, hw⟩ := Q484.CrystalFull.lift_marking v
  have hAB : WeierstrassCurve.map A (IsLocalRing.residue O) =
      WeierstrassCurve.map (w • (B : WeierstrassCurve O)) (IsLocalRing.residue O) := by
    rw [← WeierstrassCurve.map_variableChange, hw]
    exact hv.symm
  refine ⟨w, hw, hAB, ?_⟩
  constructor
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [← WeierstrassCurve.map_Δ, ← hAB]
  exact (A.map (IsLocalRing.residue O)).isUnit_Δ.ne_zero
