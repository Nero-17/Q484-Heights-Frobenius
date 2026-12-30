import Q484.CrystalFull.JetLabelPair
import Q484.CrystalFull.JetSectionCoords

open Q484.Crystal Q484.Height Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem Q484.CrystalFull.n22PairedLongResidues :
∀ (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K]
  (B : ValuationSubring K) [DecidableEq (ResidueField B)]
  (W₀ W : WeierstrassCurve B)
  (E₀ : WeierstrassCurve K) [E₀.IsElliptic] (E : WeierstrassCurve K) [E.IsElliptic]
  (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
  (_ : W₀.map B.toSubring.subtype = E₀) (_ : W₀.map (residue B) = D)
  (_ : W.map B.toSubring.subtype = E) (_ : W.map (residue B) = D)
  (N : ℕ) (_ : IsUnit (N : B))
  (_ : Nat.card (killedBy N E₀.toAffine.Point) = N^2)
  (_ : Nat.card (killedBy N E.toAffine.Point) = N^2)
  (_ : Nat.card (killedBy N D.toAffine.Point) = N^2),
  ∃ (r₀ : E₀.toAffine.Point →+ D.toAffine.Point) (r : E.toAffine.Point →+ D.toAffine.Point)
    (ℓ : killedBy N E.toAffine.Point ≃+ killedBy N E₀.toAffine.Point),
    TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E₀ D r₀ ∧
    TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
    (∀ P Q, ℓ P = Q ↔ r₀ Q.val = r P.val) ∧
    ∀ P : killedBy N E.toAffine.Point, P ≠ 0 →
      ∃ T : D.toAffine.Point, T ≠ 0 ∧ N • T = 0 ∧ r₀ (ℓ P).val = T ∧ r P.val = T ∧
        ∃ x₀ y₀ x y : B,
          B.toSubring.subtype x₀ = affineCoords E₀.toAffine (ℓ P).val false ∧
          B.toSubring.subtype y₀ = affineCoords E₀.toAffine (ℓ P).val true ∧
          B.toSubring.subtype x = affineCoords E.toAffine P.val false ∧
          B.toSubring.subtype y = affineCoords E.toAffine P.val true ∧
          residue B (x₀ - x) = 0 ∧ residue B (y₀ - y) = 0 := by
  intro K _ _ _ B _ W₀ W E₀ _ E _ D _ he₀ hd₀ he hd N hN hc₀ hc hcD
  obtain ⟨r₀, _, hr₀, e₀, h₀⟩ := jetLabelValuation B W₀ E₀ D he₀ hd₀ hN hc₀ hcD
  obtain ⟨r, _, hr, e, h⟩ := jetLabelValuation B W E D he hd hN hc hcD
  let ℓ := e.trans e₀.symm
  have pair (P : killedBy N E.toAffine.Point) : r₀ (ℓ P).val = r P.val := by
    rw [← h₀, ← h]
    exact congrArg Subtype.val (e₀.apply_symm_apply (e P))
  refine ⟨r₀, r, ℓ, hr₀, hr, ?_, ?_⟩
  · intro P Q
    constructor
    · rintro rfl
      exact pair P
    · intro eq
      apply e₀.injective
      apply Subtype.ext
      rw [h₀, h₀, pair, eq]
  · intro P hp
    have hn : r P.val ≠ 0 := by
      intro hz
      apply hp
      apply e.injective
      rw [map_zero]
      exact Subtype.ext ((h P).trans hz)
    have hn₀ : r₀ (ℓ P).val ≠ 0 := (pair P).symm ▸ hn
    refine ⟨r P.val, hn, ?_, pair P, rfl, ?_⟩
    · rw [← h]
      exact (e P).property
    · obtain ⟨a,b,ha,hb,ra,rb⟩ := jetSection_coords (R := ↥B) B.toSubring.subtype
        (residue B) E₀ D r₀ hr₀ (ℓ P).val hn₀
      obtain ⟨x,y,hx,hy,rx,ry⟩ := jetSection_coords (R := ↥B) B.toSubring.subtype
        (residue B) E D r hr P.val hn
      refine ⟨a,b,x,y,ha,hb,hx,hy,?_,?_⟩
      · rw [map_sub, ra, rx, pair, sub_self]
      · rw [map_sub, rb, ry, pair, sub_self]
