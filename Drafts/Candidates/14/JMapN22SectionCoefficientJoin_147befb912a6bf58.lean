import JMapN22CompletionResidueFinite
import JMapN22CompletionInputs
import JMapN22CompletionSectionDirect
import JMapN22CoefficientSection

theorem Q484.Crystal.n22SectionCoefficientJoin :
  ∀ (F : Type*) [Field F] [NumberField F]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  (p : ℕ) [Fact p.Prime] (_ : (p : NumberField.RingOfIntegers F) ∈ v.asIdeal),
  let O := ↥(v.adicCompletionIntegers F)
  ∃ (r e : ℕ) (hle : Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O),
    0 < r ∧ Nat.card (IsLocalRing.ResidueField O) = p ^ r ∧
    0 < e ∧ Ideal.span {(p : O)} = IsLocalRing.maximalIdeal O ^ e ∧
    let π := Ideal.Quotient.mk (Ideal.span {(p : O)})
    let ρ : (O ⧸ Ideal.span {(p : O)}) →+* IsLocalRing.ResidueField O := Ideal.Quotient.factor hle
    ∃ σ : IsLocalRing.ResidueField O →+* (O ⧸ Ideal.span {(p : O)}),
      ρ.comp σ = RingHom.id (IsLocalRing.ResidueField O) ∧
      (∀ h : ℕ, e ≤ h → ∀ x : O ⧸ Ideal.span {(p : O)},
        x ^ (Nat.card (IsLocalRing.ResidueField O) ^ h) = σ (ρ x)) ∧
      ∀ (A B : WeierstrassCurve.Affine O) [A.IsElliptic],
        A.map (IsLocalRing.residue O) = B.map (IsLocalRing.residue O) →
        ∃ W : WeierstrassCurve.Affine O, W.IsElliptic ∧
          W.map π = (A.map (IsLocalRing.residue O)).map σ ∧
          W.map π = (B.map (IsLocalRing.residue O)).map σ ∧
          Q484.Crystal.TraceFrobRelated p r W W ∧
          ∀ h : ℕ, e ≤ h → Q484.Crystal.TraceFrobRelated p (r*h) A W ∧
            Q484.Crystal.TraceFrobRelated p (r*h) B W := by
  classical
  intro F _ _ v p _ hp O
  have : Finite (IsLocalRing.ResidueField O) := Q484.n22CompletionResidueFinite F v
  have : CharP (IsLocalRing.ResidueField O) p :=
    (Q484.n22CompletionInputs (NumberField.RingOfIntegers F) F v p hp).2
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField O)
  obtain ⟨r, _, hr⟩ := FiniteField.card (IsLocalRing.ResidueField O) p
  have hq : Nat.card (IsLocalRing.ResidueField O) = p ^ (r : ℕ) := by
    rw [Nat.card_eq_fintype_card]
    exact hr
  obtain ⟨e, hle, he, heq, _, _, σ, hσ, _⟩ :=
    Q484.n22CompletionSectionDirect F v p hp
  refine ⟨(r : ℕ), e, hle, r.property, hq, he, heq, σ, hσ.1, hσ.2, ?_⟩
  intro A B _ hAB
  exact Q484.Crystal.n22CoefficientSection O p (r : ℕ) e hq hle σ hσ.1 hσ.2 A B hAB
