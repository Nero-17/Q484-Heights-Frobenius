import Mathlib

namespace Q484.Height.GeoN29

theorem traceLayerRows : ∀ {R V D : Type} [CommRing R] (I : Ideal R) (n : ℕ)
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module (R ⧸ I^(k+1)) (H k)]
    (v : R × R ≃ V)
    (a : ∀ k, ((R ⧸ I^(k+1)) × (R ⧸ I^(k+1))) ≃ₗ[R ⧸ I^(k+1)] H k)
    (reduce : ∀ k, V → H k)
    (scalar : ∀ k (x : R × R), reduce k (v x) =
      a k (Ideal.Quotient.mk (I^(k+1)) x.1, Ideal.Quotient.mk (I^(k+1)) x.2))
    (β : D) (T : D → V → V) (pull : ∀ k, D → Module.End (R ⧸ I^(k+1)) (H k))
    (upper : ∀ z, pull (n+1) β (reduce (n+1) z) = reduce (n+1) (T β z))
    (lower : ∀ z, pull n β (reduce n z) = reduce n (T β z)),
    let w := fun k => (Module.Basis.finTwoProd (R ⧸ I^(k+1))).map (a k)
    (LinearMap.toMatrix (w (n+1)) (w (n+1)) (pull (n+1) β)).transpose.map
      (Ideal.Quotient.factor (show I^(n+1+1) ≤ I^(n+1) from
        Ideal.pow_le_pow_right (Nat.le_succ (n+1)))) =
      (LinearMap.toMatrix (w n) (w n) (pull n β)).transpose := by
  intro R V D _ I n H _ _ v a reduce scalar β T pull upper lower w
  have le : I^(n+1+1) ≤ I^(n+1) := Ideal.pow_le_pow_right (Nat.le_succ (n+1))
  let f := Ideal.Quotient.factor le
  have coords (k : ℕ) (h : ∀ z, pull k β (reduce k z) = reduce k (T β z)) (x : R × R) :
      (a k).symm (pull k β (a k (Ideal.Quotient.mk (I^(k+1)) x.1,
        Ideal.Quotient.mk (I^(k+1)) x.2))) =
        (Ideal.Quotient.mk (I^(k+1)) (v.symm (T β (v x))).1,
         Ideal.Quotient.mk (I^(k+1)) (v.symm (T β (v x))).2) := by
    rw [← scalar k x, h]
    apply (a k).injective
    rw [LinearEquiv.apply_symm_apply]
    rw [← scalar k (v.symm (T β (v x))), Equiv.apply_symm_apply]
  have pair (x : R × R) :
      Prod.map f f ((a (n+1)).symm (pull (n+1) β (a (n+1)
        (Ideal.Quotient.mk (I^(n+1+1)) x.1, Ideal.Quotient.mk (I^(n+1+1)) x.2)))) =
      (a n).symm (pull n β (a n
        (Ideal.Quotient.mk (I^(n+1)) x.1, Ideal.Quotient.mk (I^(n+1)) x.2))) := by
    rw [coords (n+1) upper x, coords n lower x]
    rfl
  have first := pair (1,0)
  have second := pair (0,1)
  simp only [map_one, map_zero] at first second
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst first
  · exact congrArg Prod.snd first
  · exact congrArg Prod.fst second
  · exact congrArg Prod.snd second

end Q484.Height.GeoN29
