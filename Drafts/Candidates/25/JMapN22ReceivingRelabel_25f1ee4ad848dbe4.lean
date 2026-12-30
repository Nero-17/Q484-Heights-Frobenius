import JMapN22PairedLongResidues
import JMapN22ProjectedResidueLabel
open IsLocalRing Q484.Height.MarkedProjection Q484.Main Q484.AddGraph Q484.Local Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Height Q484.AddSection Q484.AddChange Q484.Geometry Q484.Projection.ProjectiveChart CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22ReceivingRelabel :
∀ (L F K : Type) [Field L] [Field F] [Field K] [Algebra L F] [Algebra L K]
    [DecidableEq K] [CharZero K] [IsAlgClosed K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (N : ℕ) (_ : IsUnit (N : B))
    (_ : Nat.card (killedBy N D.toAffine.Point) = N^2)
    (A₀ : AbelianVariety L) (E₀ : VectorExtension A₀)
    (e₀ : A₀.variety.left ⟶ space (Fin 3) L)
    («η₀» : F →ₐ[L] K) (W₀ : WeierstrassCurve K)
    (f₀ : killedBy N W₀.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (π₀ : killedBy N (E₀.ambientPoints F) ≃+ killedBy N D.toAffine.Point)
    (H₀ : WeierstrassCurve.Affine K) [W₀.IsElliptic] [H₀.IsElliptic]
    (h1₀ : H₀.a₁ = 0) (h2₀ : H₀.a₂ = 0) (h3₀ : H₀.a₃ = 0)
    (h4₀ : H₀.a₄ = -W₀.c₄/48) (h6₀ : H₀.a₆ = -W₀.c₆/864)
    (_ : ∀ P : killedBy N (E₀.ambientPoints F), P ≠ 0 →
      ∃ x y : F,
        (∃ hy : (E₀.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e₀ ⁻¹ᵁ U L 2,
          pivotRatios e₀ 2 (E₀.project _ P.val) hy = ![x,y,1]) ∧
        (∃ h, gridModelEquiv W₀.toAffine H₀ h1₀ h2₀ h3₀ h4₀ h6₀ (jetLabelPoint f₀ (π₀ P).val) =
          .some («η₀» x) («η₀» y) h))
    (u₀ : A₀.pointsOver K ≃+ W₀.toAffine.Point)
    (_ : VectorCubicRep e₀ (u₀.trans (gridModelEquiv W₀.toAffine H₀ h1₀ h2₀ h3₀ h4₀ h6₀)))
    (r₀ : W₀.toAffine.Point → D.toAffine.Point)
    (_ : ∀ Q, (f₀ Q).val = r₀ Q.val)
    (M₀ : WeierstrassCurve B) (_ : M₀.map B.toSubring.subtype = W₀)
    (_ : M₀.map (residue B) = D)
    (_ : Nat.card (killedBy N W₀.toAffine.Point) = N^2)
    (_ : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) W₀ D r₀)
    (A : AbelianVariety L) (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L)
    («η» : F →ₐ[L] K) (W : WeierstrassCurve K)
    (f : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (π : killedBy N (E.ambientPoints F) ≃+ killedBy N D.toAffine.Point)
    (H : WeierstrassCurve.Affine K) [W.IsElliptic] [H.IsElliptic]
    (h1 : H.a₁ = 0) (h2 : H.a₂ = 0) (h3 : H.a₃ = 0)
    (h4 : H.a₄ = -W.c₄/48) (h6 : H.a₆ = -W.c₆/864)
    (_ : ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
      ∃ x y : F,
        (∃ hy : (E.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (E.project _ P.val) hy = ![x,y,1]) ∧
        (∃ h, gridModelEquiv W.toAffine H h1 h2 h3 h4 h6 (jetLabelPoint f (π P).val) =
          .some («η» x) («η» y) h))
    (u : A.pointsOver K ≃+ W.toAffine.Point)
    (_ : VectorCubicRep e (u.trans (gridModelEquiv W.toAffine H h1 h2 h3 h4 h6)))
    (r : W.toAffine.Point → D.toAffine.Point)
    (_ : ∀ Q, (f Q).val = r Q.val)
    (M : WeierstrassCurve B) (_ : M.map B.toSubring.subtype = W)
    (_ : M.map (residue B) = D)
    (_ : Nat.card (killedBy N W.toAffine.Point) = N^2)
    (_ : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) W D r),
    let relabel := π₀.trans π.symm
    ∃ ℓ : killedBy N W.toAffine.Point ≃+ killedBy N W₀.toAffine.Point,
      ∀ Y : killedBy N (E₀.ambientPoints F), Y ≠ 0 →
        let P := u (E.project _ (changePoint E «η» (relabel Y).val))
        let Q := u₀ (E₀.project _ (changePoint E₀ «η₀» Y.val))
        relabel Y ≠ 0 ∧ r P = (π₀ Y).val ∧ r₀ Q = (π₀ Y).val ∧
        (π₀ Y).val ≠ 0 ∧
        (∃ hP : N • P = 0, (ℓ ⟨P,hP⟩).val = Q) ∧
        ∃ x₀ y₀ x y : B,
          B.toSubring.subtype x₀ = affineCoords W₀.toAffine Q false ∧
          B.toSubring.subtype y₀ = affineCoords W₀.toAffine Q true ∧
          B.toSubring.subtype x = affineCoords W.toAffine P false ∧
          B.toSubring.subtype y = affineCoords W.toAffine P true ∧
          residue B (x₀ - x) = 0 ∧ residue B (y₀ - y) = 0 := by
  intro L F K _ _ _ _ _ _ _ _ B _ D _ N hN hcD
  intro A₀ E₀ e₀ σ₀ W₀ f₀ π₀ H₀ _ _ a₀ b₀ c₀ d₀ g₀ hv₀ u₀ hu₀ r₀ hf₀ M₀ hm₀ hd₀ hc₀ hr₀
  intro A E e σ W f π H _ _ a b c d g hv u hu r hf M hm hd hc hr relabel
  obtain ⟨s₀,s,ℓ,hs₀,hs,graph,coords⟩ :=
    n22PairedLongResidues K B M₀ M W₀ W D hm₀ hd₀ hm hd N hN hc₀ hc hcD
  have eq₀ := TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) hs₀ hr₀
  have eq := TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) hs hr
  refine ⟨ℓ, ?_⟩
  intro Y hY P Q
  have hn : relabel Y ≠ 0 := (map_ne_zero_iff _ relabel.injective).mpr hY
  have ht : π (relabel Y) = π₀ Y := π.apply_symm_apply (π₀ Y)
  have hz : (π₀ Y).val ≠ 0 := fun h =>
    ((map_ne_zero_iff _ π₀.injective).mpr hY) (Subtype.ext h)
  obtain ⟨hp, rp⟩ := n22ProjectedResidueLabel L F K (ResidueField B)
    A E e N σ D W f π H a b c d g hv u hu r hf (relabel Y) hn
  obtain ⟨hq, rq⟩ := n22ProjectedResidueLabel L F K (ResidueField B)
    A₀ E₀ e₀ N σ₀ D W₀ f₀ π₀ H₀ a₀ b₀ c₀ d₀ g₀ hv₀ u₀ hu₀ r₀ hf₀ Y hY
  change P = _ at hp
  change Q = _ at hq
  have rp' : r P = (π₀ Y).val := rp.trans (congrArg Subtype.val ht)
  have rq' : r₀ Q = (π₀ Y).val := rq
  have np : N • P = 0 := by
    rw [hp, jetLabelPoint_val f _ (π (relabel Y)).property]
    exact (f.symm (π (relabel Y))).property
  have nq : N • Q = 0 := by
    rw [hq, jetLabelPoint_val f₀ _ (π₀ Y).property]
    exact (f₀.symm (π₀ Y)).property
  let X : killedBy N W.toAffine.Point := ⟨P,np⟩
  have sp : s P = (π₀ Y).val := (congrFun eq P).trans rp'
  have sq : s₀ Q = (π₀ Y).val := (congrFun eq₀ Q).trans rq'
  have hpair : ℓ X = ⟨Q,nq⟩ := (graph X ⟨Q,nq⟩).mpr (sq.trans sp.symm)
  have hx : X ≠ 0 := by
    intro h
    apply hz
    exact sp.symm.trans ((congrArg (fun w : killedBy N W.toAffine.Point => s w.val) h).trans (map_zero s))
  refine ⟨hn,rp',rq',hz,⟨np,congrArg Subtype.val hpair⟩,?_⟩
  obtain ⟨_,_,_,_,_,hw⟩ := coords X hx
  rw [hpair] at hw
  exact hw
