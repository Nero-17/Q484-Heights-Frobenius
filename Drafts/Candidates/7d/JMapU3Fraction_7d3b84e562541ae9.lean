import Q484.Readout.GridPoints

namespace Q484.Readout

theorem u3FractionRows {F : Type} [Field F] [CharZero F] {I M : Type}
    [AddCommGroup M] {N : ℕ} (hN : 0 < N) (R Q : M) (hq : N • Q = R)
    (a : (I → ZMod N) →+ M) (bij : Function.Bijective (Q484.Readout.gridPoint Q a))
    (x : F) (Y : M) (T : I → M) :
    (∃ j : Fin N, x = (j.val : F) / N ∧ N • Y = j.val • R ∧ ∀ i, N • T i = 0) ↔
    ∃! y : Q484.Readout.FullGrid I N, x = (y.1.val : F) / N ∧
      y.1.val • Q + a y.2.1 = Y ∧ (∀ i, a (y.2.2 i) = T i) := by
  have hn : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨j,hx,hy,ht⟩
    let row : GridPoints I N Q := ⟨(j,Y,T), by
      change N • Y = j.val • (N • Q)
      rw [hq,hy], ht⟩
    obtain ⟨y,ey⟩ := bij.2 row
    have eq := congrArg Subtype.val ey
    change (y.1, y.1.val • Q + a y.2.1, fun i => a (y.2.2 i)) = (j,Y,T) at eq
    have ej := (Prod.mk.inj eq).1
    have ep := Prod.mk.inj (Prod.mk.inj eq).2
    refine ⟨y,⟨by rw [ej,hx],ep.1,fun i => congrFun ep.2 i⟩,?_⟩
    rintro z ⟨hz,hY,hT⟩
    have e : (z.1.val : F) = (j.val : F) := by
      have h := congrArg (fun t : F => t * N) (hz.symm.trans hx)
      simpa only [div_mul_cancel₀ _ hn] using h
    have ez : z.1 = j := Fin.ext (Nat.cast_injective (R := F) e)
    apply bij.1
    rw [ey]
    apply Subtype.ext
    exact Prod.ext ez (Prod.ext hY (funext hT))
  · rintro ⟨y,⟨hx,hy,ht⟩,_⟩
    refine ⟨y.1,hx,?_,?_⟩
    · rw [← hy,← hq]
      exact (gridPoint Q a y).property.1
    · intro i
      rw [← ht i]
      exact (gridPoint Q a y).property.2 i

end Q484.Readout
