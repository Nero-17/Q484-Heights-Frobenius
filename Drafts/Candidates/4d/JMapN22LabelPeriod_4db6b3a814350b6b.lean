import Q484.CrystalFull.JetLabelAux
import Q484.CrystalFull.JetModelSlopePeriod

namespace Q484.Crystal

set_option maxHeartbeats 2400000 in
theorem n22LabelPeriod {R k F : Type} [CommRing R] [Field k] [DecidableEq k]
    [Field F] [DecidableEq F] [CharZero F]
    (E : WeierstrassCurve F) (D : WeierstrassCurve k)
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (W : WeierstrassCurve R) (i : R →+* F) (π : R →+* k)
    (localUnit : ∀ a, π a ≠ 0 → IsUnit a)
    (he : E = W.map i) (hd : D = W.map π)
    (hr : Q484.Crystal.TracePointResidue i π E D r)
    (N : ℕ) (unit : IsUnit (N : R)) (aux : Q484.CrystalFull.JetLabelAux E D r)
    (cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (j : F →+* ℂ) (L : PeriodPair)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP u ≠ L.weierstrassP w →
      L.weierstrassP (u+w) = ((L.derivWeierstrassP u - L.derivWeierstrassP w) /
        (2*(L.weierstrassP u - L.weierstrassP w)))^2 - L.weierstrassP u - L.weierstrassP w)
    (z : D.toAffine.Point → ℂ)
    (add : ∀ T U, N • T = 0 → N • U = 0 → z T + z U - z (T+U) ∈ L.lattice)
    (mem : ∀ T, N • T = 0 → T ≠ 0 → z T ∉ L.lattice)
    (coords : ∀ T, N • T = 0 → T ≠ 0 → ∀ P : E.toAffine.Point, N • P = 0 → r P = T →
      L.weierstrassP (z T) = j (Q484.Crystal.affineCoords E.toAffine P false + E.b₂/12) ∧
      L.derivWeierstrassP (z T) = j (2*Q484.Crystal.affineCoords E.toAffine P true +
        E.a₁*Q484.Crystal.affineCoords E.toAffine P false + E.a₃)) :
    ∃ (e : Q484.Height.killedBy N E.toAffine.Point ≃+ Q484.Height.killedBy N D.toAffine.Point)
      (η : L.lattice.toAddSubgroup →+ ℂ) (t : D.toAffine.Point → ℂ) (b : D.toAffine.Point → F),
      (∀ P, (e P).val = r P.val) ∧
      (∀ T, N • T = 0 → N • Q484.CrystalFull.jetLabelPoint e T = 0 ∧
        r (Q484.CrystalFull.jetLabelPoint e T) = T) ∧
      (∀ u ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup,
        Q484.Crystal.tracePeriodZeta L (u+w.val) = Q484.Crystal.tracePeriodZeta L u + η w) ∧
      (∀ T, N • T = 0 → ∃ w : L.lattice.toAddSubgroup, w.val = N • z T ∧ (N:ℂ)*t T = η w) ∧
      (∀ T, N • T = 0 → T ≠ 0 → j (b T) = t T - Q484.Crystal.tracePeriodZeta L (z T)) ∧
      Q484.CrystalFull.JetModelSlopeLaw D E e b := by
  obtain ⟨e, red⟩ := Q484.CrystalFull.jetLabelEquivOfAux E D r W i π localUnit he hd hr
    unit aux cardE cardD
  have lift := Q484.CrystalFull.jetLabelPoint_spec e r red
  have hn : 0 < N := Nat.pos_of_ne_zero (fun h =>
    (unit.map i).ne_zero (by rw [h,Nat.cast_zero,map_zero]))
  obtain ⟨η,t,b,quasi,period,value,law⟩ := Q484.CrystalFull.jetModelSlopePeriod D E e hn
    cardD j L secant z add mem (fun T ht nt =>
      coords T ht nt _ (lift T ht).1 (lift T ht).2)
  exact ⟨e,η,t,b,red,lift,quasi,period,value,law⟩

end Q484.Crystal
