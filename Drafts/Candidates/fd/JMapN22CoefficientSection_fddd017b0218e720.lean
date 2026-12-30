import Q484.Crystal.TraceTransportCurveCongr

theorem Q484.Crystal.n22CoefficientSection :
  ∀ (O : Type*) [CommRing O] [IsLocalRing O]
    (p r e : ℕ) [Fact p.Prime] [Finite (IsLocalRing.ResidueField O)]
    (hq : Nat.card (IsLocalRing.ResidueField O) = p ^ r)
    (hle : Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O),
    let π := Ideal.Quotient.mk (Ideal.span {(p : O)})
    let ρ : (O ⧸ Ideal.span {(p : O)}) →+* IsLocalRing.ResidueField O := Ideal.Quotient.factor hle
    ∀ (σ : IsLocalRing.ResidueField O →+* (O ⧸ Ideal.span {(p : O)})),
      ρ.comp σ = RingHom.id (IsLocalRing.ResidueField O) →
      (∀ h : ℕ, e ≤ h → ∀ x : O ⧸ Ideal.span {(p : O)},
        x ^ (Nat.card (IsLocalRing.ResidueField O) ^ h) = σ (ρ x)) →
      ∀ (A B : WeierstrassCurve.Affine O) [A.IsElliptic],
        A.map (IsLocalRing.residue O) = B.map (IsLocalRing.residue O) →
        ∃ W : WeierstrassCurve.Affine O, W.IsElliptic ∧
          W.map π = (A.map (IsLocalRing.residue O)).map σ ∧
          W.map π = (B.map (IsLocalRing.residue O)).map σ ∧
          Q484.Crystal.TraceFrobRelated p r W W ∧
          ∀ h : ℕ, e ≤ h → Q484.Crystal.TraceFrobRelated p (r*h) A W ∧
            Q484.Crystal.TraceFrobRelated p (r*h) B W := by
  classical
  intro O _ _ p r e _ _ hq hle π ρ σ hσ hpow A B _ hAB
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have red (x : O) : ρ (π x) = IsLocalRing.residue O x := by rfl
  have step (h : ℕ) (hh : e ≤ h) (x : O) :
      π (x ^ (p ^ (r * h))) = σ (IsLocalRing.residue O x) := by
    rw [map_pow, pow_mul, ← hq, hpow h hh, red]
  let W : WeierstrassCurve.Affine O :=
    ⟨A.a₁ ^ (p ^ (r * e)), A.a₂ ^ (p ^ (r * e)), A.a₃ ^ (p ^ (r * e)),
      A.a₄ ^ (p ^ (r * e)), A.a₆ ^ (p ^ (r * e))⟩
  have hA : W.map π = (A.map (IsLocalRing.residue O)).map σ := by
    apply WeierstrassCurve.ext <;> exact step e le_rfl _
  have hB : W.map π = (B.map (IsLocalRing.residue O)).map σ := by
    rw [← hAB]
    exact hA
  have elliptic : W.IsElliptic := by
    constructor
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    have hmap := hA
    unfold WeierstrassCurve.Affine.map at hmap
    rw [← red, ← WeierstrassCurve.map_Δ, hmap, WeierstrassCurve.map_Δ,
      ← RingHom.comp_apply, hσ, RingHom.id_apply]
    exact (A.map (IsLocalRing.residue O)).isUnit_Δ.ne_zero
  have fixed (x : IsLocalRing.ResidueField O) : σ x ^ (p ^ r) = σ x := by
    rw [← map_pow, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have stable (x y : O) (hy : π y = σ (IsLocalRing.residue O x)) :
      y - y ^ (p ^ r) ∈ Ideal.span {(p : O)} := by
    apply Ideal.Quotient.eq.mp
    change π y = π (y ^ (p ^ r))
    rw [map_pow, hy, fixed]
  have related (X : WeierstrassCurve.Affine O)
      (hX : W.map π = (X.map (IsLocalRing.residue O)).map σ)
      (h : ℕ) (hh : e ≤ h) : Q484.Crystal.TraceFrobRelated p (r * h) X W := by
    have coeff (x y : O) (hy : π y = σ (IsLocalRing.residue O x)) :
        y - x ^ (p ^ (r * h)) ∈ Ideal.span {(p : O)} := by
      apply Ideal.Quotient.eq.mp
      exact hy.trans (step h hh x).symm
    exact ⟨coeff X.a₁ W.a₁ (congrArg WeierstrassCurve.a₁ hX),
      coeff X.a₂ W.a₂ (congrArg WeierstrassCurve.a₂ hX),
      coeff X.a₃ W.a₃ (congrArg WeierstrassCurve.a₃ hX),
      coeff X.a₄ W.a₄ (congrArg WeierstrassCurve.a₄ hX),
      coeff X.a₆ W.a₆ (congrArg WeierstrassCurve.a₆ hX)⟩
  exact ⟨W, elliptic, hA, hB,
    ⟨stable A.a₁ W.a₁ (congrArg WeierstrassCurve.a₁ hA),
      stable A.a₂ W.a₂ (congrArg WeierstrassCurve.a₂ hA),
      stable A.a₃ W.a₃ (congrArg WeierstrassCurve.a₃ hA),
      stable A.a₄ W.a₄ (congrArg WeierstrassCurve.a₄ hA),
      stable A.a₆ W.a₆ (congrArg WeierstrassCurve.a₆ hA)⟩,
    fun h hh => ⟨related A hA h hh, related B hB h hh⟩⟩
