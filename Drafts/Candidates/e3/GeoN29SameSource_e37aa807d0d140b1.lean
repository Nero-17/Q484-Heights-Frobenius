import Q484.CrystalFull.TransportSourceAt

namespace Q484.Crystal
open Filter
set_option maxHeartbeats 5500000

theorem geoN29SameSource : ∀ {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
    (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (X : Matrix (Fin 2) (Fin 2) R)
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p:R)})^(n+1)))
    (Test : ∀ n : ℕ, (Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p:R)})^(n+1)) → Prop) → Prop)
    (hz : ∀ n Q, Test n Q → Q (Z n))
    (J : ℕ → Type) (a : ∀ m, J m → TraceFrobRelated p (r*m) A W)
    (tests : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
      Test n (TransportDoubleSource (traceTransportPadicPD p _) (n+1)
        (A.map π) (W.map π) p (r*m) (X.map π))),
    ∀ᶠ m : ℕ in atTop, ∀ (j : J m) (n : ℕ),
      let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
      ((a m j).matrix hu).map π * X.map π = Z n * ((a m j).matrix hu).map π := by
  intro R _ p r _ _ _ A W _ _ hu X Z Test hz J a tests
  filter_upwards [tests] with m hm
  intro j n π
  apply transport_source_square (a m j) hu X n (Z n)
  intro P
  have hn : (p : R ⧸ (Ideal.span {(p:R)})^(n+1))^(n+1) = 0 := by
    rw [← map_natCast π, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact TransportLiftDiagram.ofDoubleSource (Ideal.subset_span (Set.mem_singleton _))
    _ rfl (Fact.out : p.Prime) hn P (hz n _ (hm n))

end Q484.Crystal
