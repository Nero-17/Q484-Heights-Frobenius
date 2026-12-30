import Q484.Crystal.TraceTransportBasis

namespace Q484.Height.GeoN29
open scoped Q484.Crystal
set_option maxHeartbeats 6500000
set_option maxRecDepth 9500

theorem traceLayerTransition : ∀ {R : Type} [CommRing R] (I : Ideal R)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (n : ℕ),
    let V := (Q484.Crystal.curveCech R W.CoordinateRing (Q484.Crystal.pdInfinityRing W)
      (Q484.Crystal.pdAffineIntersection W)).homology
    let H := fun k : ℕ => (Q484.Crystal.curveCech (R ⧸ I^(k+1))
      (W.map (algebraMap R (R ⧸ I^(k+1)))).CoordinateRing
      (Q484.Crystal.pdInfinityRing (W.map (algebraMap R (R ⧸ I^(k+1)))))
      (Q484.Crystal.pdAffineIntersection (W.map (algebraMap R (R ⧸ I^(k+1)))))).homology
    let reduce : ∀ k, V → H k := fun k z => (Q484.Crystal.traceCurveExtension W (R ⧸ I^(k+1))).map z
    Function.Surjective (reduce (n+1)) ∧
    ∃ d : H (n+1) → H n, (∀ z, d (reduce (n+1) z) = reduce n z) ∧
      (∀ f : H (n+1) → H n, (∀ z, f (reduce (n+1) z) = reduce n z) → f = d) ∧
      ∀ {D : Type} (β : D) (T : D → V → V) (pull : ∀ k, D → H k → H k),
        (∀ z, pull (n+1) β (reduce (n+1) z) = reduce (n+1) (T β z)) →
        (∀ z, pull n β (reduce n z) = reduce n (T β z)) →
        ∀ x, d (pull (n+1) β x) = pull n β (d x) := by
  intro R _ I W _ n V H reduce
  let a := fun k : ℕ => (Q484.Crystal.traceTransportBasis (W.map (algebraMap R (R ⧸ I^(k+1))))).equiv
  have scalar (k : ℕ) (x : R × R) :
      reduce k ((Q484.Crystal.traceTransportBasis W).equiv x) =
        a k (Ideal.Quotient.mk (I^(k+1)) x.1, Ideal.Quotient.mk (I^(k+1)) x.2) :=
    Q484.Crystal.trace_transport_basis_scalar W (R ⧸ I^(k+1)) x
  have onto : Function.Surjective (reduce (n+1)) := by
    intro y
    obtain ⟨⟨u, v⟩, h⟩ := (a (n+1)).surjective y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective v
    refine ⟨(Q484.Crystal.traceTransportBasis W).equiv (r,s), ?_⟩
    rw [scalar]
    exact (congrArg (a (n+1)) (Prod.ext hr hs)).trans h
  have le : I^(n+1+1) ≤ I^(n+1) := Ideal.pow_le_pow_right (Nat.le_succ (n+1))
  let d : H (n+1) → H n := fun y => a n
    (Ideal.Quotient.factor le ((a (n+1)).symm y).1,
     Ideal.Quotient.factor le ((a (n+1)).symm y).2)
  have comp (z : V) : d (reduce (n+1) z) = reduce n z := by
    obtain ⟨x, rfl⟩ := (Q484.Crystal.traceTransportBasis W).equiv.surjective z
    rw [scalar, scalar]
    simp only [d, LinearEquiv.symm_apply_apply, Ideal.Quotient.factor_mk]
  refine ⟨onto, d, comp, ?_, ?_⟩
  · intro f hf
    funext y
    obtain ⟨z, rfl⟩ := onto y
    exact (hf z).trans (comp z).symm
  · intro D β T pull upper lower x
    obtain ⟨z, rfl⟩ := onto x
    rw [upper, comp, comp, lower]

end Q484.Height.GeoN29
