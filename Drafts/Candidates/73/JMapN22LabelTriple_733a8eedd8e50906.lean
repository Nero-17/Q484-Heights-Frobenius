import Q484.HeightFull.LongDivisionLabel
import Q484.CrystalFull.JetSectionReceiving

namespace Q484.Crystal

theorem n22LabelTriple {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F]
    [CharZero F] [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) (N : ℕ)
    (e : Q484.Height.killedBy N E.toAffine.Point ≃+ Q484.Height.killedBy N D.toAffine.Point)
    (g : F →+* K) (b : D.toAffine.Point → F)
    (T : D.toAffine.Point) (ht : N • T = 0) (ne : T ≠ 0) :
    let P := Q484.CrystalFull.jetLabelPoint e T
    let Q := Q484.HeightDisk.jetPointMap E g P
    N • Q = 0 ∧ Q ≠ 0 ∧
    Q484.CrystalFull.jetSectionTriple E P (b T) g =
      Q484.CrystalFull.jetSectionTriple (E.map g) Q (g (b T)) (RingHom.id K) := by
  let P := Q484.CrystalFull.jetLabelPoint e T
  have hp : N • P = 0 := by
    unfold P
    rw [Q484.CrystalFull.jetLabelPoint_val e T ht]
    exact (e.symm ⟨T,ht⟩).property
  have nz : P ≠ 0 := by
    unfold P
    rw [Q484.CrystalFull.jetLabelPoint_val e T ht]
    intro h
    have eq : e.symm ⟨T,ht⟩ = 0 := Subtype.ext h
    exact ne (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  change N • Q484.HeightDisk.jetPointMap E g P = 0 ∧ Q484.HeightDisk.jetPointMap E g P ≠ 0 ∧
    Q484.CrystalFull.jetSectionTriple E P (b T) g =
      Q484.CrystalFull.jetSectionTriple (E.map g) (Q484.HeightDisk.jetPointMap E g P)
        (g (b T)) (RingHom.id K)
  refine ⟨by rw [← map_nsmul,hp,map_zero], ?_, ?_⟩
  · intro h
    exact nz (Q484.HeightDisk.jetPointMap_inj E g (h.trans (map_zero _).symm))
  · simp only [Q484.CrystalFull.jetSectionTriple, RingHom.id_apply,
      Q484.HeightDisk.jetPointMap_coords, WeierstrassCurve.map_b₂,
      map_add, map_mul, map_ofNat, map_div₀] <;> rfl

end Q484.Crystal
