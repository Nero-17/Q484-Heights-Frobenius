import JMapSevenN7FullOverlapMap
import JPackSevenNormalizedOverlap

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192

private theorem overlapEndId {O I : Type} [CommRing O] (C : Ideal (MvPolynomial I O))
    (t : MvPolynomial I O ⧸ C) (E : Localization.Away t →+* Localization.Away t) :
    let m := algebraMap (MvPolynomial I O ⧸ C) (Localization.Away t)
    (∀ a, E (m (Ideal.Quotient.mk C (MvPolynomial.C a))) = m (Ideal.Quotient.mk C (MvPolynomial.C a))) →
    (∀ k, E (m (Ideal.Quotient.mk C (MvPolynomial.X k))) = m (Ideal.Quotient.mk C (MvPolynomial.X k))) →
    E = RingHom.id _ := by
  intro m hc hz
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  have eq : (E.comp m).comp (Ideal.Quotient.mk C) = m.comp (Ideal.Quotient.mk C) :=
    MvPolynomial.ringHom_ext hc hz
  apply RingHom.ext
  intro a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun eq q

private theorem overlapSatLe {S R : Type} [CommRing S] [CommRing R]
    (t : R) (θ : S →+* Localization.Away t) (π z : S) (p x : R)
    (u : Localization.Away t) :
    let m := algebraMap R (Localization.Away t)
    m t * u = 1 → θ π = m p → θ z = m x * u →
    Ideal.map θ (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) ≤
      Ideal.map m (JPGeoSatIdeal p (Ideal.span (Set.range (fun _ : Unit => x)))) := by
  intro m hu hp hx
  let w : (Localization.Away t)ˣ := ⟨u,m t,(mul_comm _ _).trans hu,hu⟩
  have h : Ideal.map θ (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) ≤
      JPGeoSatIdeal (θ π) (Ideal.span (Set.range (fun _ : Unit => θ z))) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    obtain ⟨n,hn⟩ := ha
    rw [Ideal.mem_comap]
    refine ⟨n,?_⟩
    rw [← map_pow,← map_mul]
    have ht := Ideal.mem_map_of_mem θ hn
    rw [Ideal.map_span,← Set.range_comp] at ht
    exact ht
  rw [hp,hx] at h
  exact h.trans_eq ((n7_unit_hyperplane (m p) (m x) w).trans (n7_overlap_hyperplane p x t).symm)


private def overlapTransition {O I : Type} [CommRing O]
    (C : I → Ideal (MvPolynomial I O)) (π : O) (j r : I) : Prop :=
    let R := fun i => MvPolynomial I O ⧸ C i
    let z := fun i k => Ideal.Quotient.mk (C i) (MvPolynomial.X k)
    let c := fun i => (Ideal.Quotient.mk (C i)).comp MvPolynomial.C
    let m := algebraMap (R j) (Localization.Away (z j r))
    ∃ (u : Localization.Away (z j r)) (θ : R r →+* Localization.Away (z j r)),
      m (z j r) * u = 1 ∧ (∀ k, θ (z r k) = m (z j k) * u) ∧
      θ.comp (c r) = m.comp (c j) ∧ θ (c r π) = m (c j π)

/-- The two localizations use the scalar maps induced by the original polynomial coefficients. -/
def N7FullOverlapAgreement {O I : Type} [CommRing O]
    (C : I → Ideal (MvPolynomial I O)) (π : O) (j r i : I) : Prop :=
    let R := fun i => MvPolynomial I O ⧸ C i
    let z := fun i k => Ideal.Quotient.mk (C i) (MvPolynomial.X k)
    let c := fun i => (Ideal.Quotient.mk (C i)).comp MvPolynomial.C
    let m := algebraMap (R j) (Localization.Away (z j r))
    let n := algebraMap (R r) (Localization.Away (z r j))
    let H := fun l => JPGeoSatIdeal (c l π) (Ideal.span (Set.range (fun _ : Unit => z l i)))
    letI := (m.comp (c j)).toAlgebra
    letI := (n.comp (c r)).toAlgebra
    ∃ (u : Localization.Away (z j r)) (v : Localization.Away (z r j))
      (θ : R r →+* Localization.Away (z j r)) (φ : R j →+* Localization.Away (z r j))
      (e : Localization.Away (z r j) ≃ₐ[O] Localization.Away (z j r)),
      m (z j r) * u = 1 ∧ n (z r j) * v = 1 ∧
      (∀ k, θ (z r k) = m (z j k) * u) ∧ (∀ k, φ (z j k) = n (z r k) * v) ∧
      (∀ a, e (n a) = θ a) ∧ (∀ a, e.symm (m a) = φ a) ∧
      (∀ a, e.symm (e a) = a) ∧ (∀ a, e (e.symm a) = a) ∧
      Ideal.map θ (H r) = Ideal.map m (H j) ∧
      Ideal.map e.toAlgHom.toRingHom (Ideal.map n (H r)) = Ideal.map m (H j)

private theorem overlapFromTransitions {O I : Type} [CommRing O]
    (C : I → Ideal (MvPolynomial I O)) (π : O) (j r i : I)
    (diag : ∀ l, Ideal.Quotient.mk (C l) (MvPolynomial.X l) = 1)
    (forward : overlapTransition C π j r) (backwardMap : overlapTransition C π r j) :
    N7FullOverlapAgreement C π j r i := by
  unfold N7FullOverlapAgreement
  intro R z c m n H
  letI : Algebra O (Localization.Away (z j r)) := (m.comp (c j)).toAlgebra
  letI : Algebra O (Localization.Away (z r j)) := (n.comp (c r)).toAlgebra
  have hz (l : I) : z l l = 1 := diag l
  obtain ⟨u,θ,hu,ht,hc,hp⟩ := forward
  obtain ⟨v,φ,hv,hs,hd,hq⟩ := backwardMap
  change ∀ k, θ (z r k) = m (z j k) * u at ht
  change ∀ k, φ (z j k) = n (z r k) * v at hs
  change m (z j r) * u = 1 at hu
  change n (z r j) * v = 1 at hv
  have htu : θ (z r j) = u := by rw [ht,hz,map_one,one_mul]
  have hsv : φ (z j r) = v := by rw [hs,hz,map_one,one_mul]
  have tu : IsUnit (θ (z r j)) :=
    ⟨⟨u,m (z j r),(mul_comm _ _).trans hu,hu⟩,htu.symm⟩
  have sv : IsUnit (φ (z j r)) :=
    ⟨⟨v,n (z r j),(mul_comm _ _).trans hv,hv⟩,hsv.symm⟩
  let E : Localization.Away (z r j) →+* Localization.Away (z j r) :=
    IsLocalization.Away.lift (g := θ) (z r j) tu
  let B : Localization.Away (z j r) →+* Localization.Away (z r j) :=
    IsLocalization.Away.lift (g := φ) (z j r) sv
  have en (a : R r) : E (n a) = θ a := IsLocalization.Away.lift_eq (S := Localization.Away (z r j)) (g := θ) (z r j) tu a
  have bm (a : R j) : B (m a) = φ a := IsLocalization.Away.lift_eq (S := Localization.Away (z j r)) (g := φ) (z j r) sv a
  have ev : E v = m (z j r) := by
    refine left_inv_eq_right_inv ?_ ((mul_comm _ _).trans hu)
    rw [mul_comm, ← htu, ← en, ← map_mul,hv,map_one]
  have bu : B u = n (z r j) := by
    refine left_inv_eq_right_inv ?_ ((mul_comm _ _).trans hv)
    rw [mul_comm, ← hsv, ← bm, ← map_mul,hu,map_one]
  have ec (a : O) : E (n (c r a)) = m (c j a) := (en _).trans (DFunLike.congr_fun hc a)
  have bc (a : O) : B (m (c j a)) = n (c r a) := (bm _).trans (DFunLike.congr_fun hd a)
  have eb : E.comp B = RingHom.id _ := by
    apply overlapEndId (C j) (z j r)
    · intro a
      exact (congrArg E (bc a)).trans (ec a)
    · intro k
      change E (B (m (z j k))) = m (z j k)
      rw [bm,hs,map_mul,en,ht,ev,mul_assoc,mul_comm u,hu,mul_one]
  have be : B.comp E = RingHom.id _ := by
    apply overlapEndId (C r) (z r j)
    · intro a
      exact (congrArg B (ec a)).trans (bc a)
    · intro k
      change B (E (n (z r k))) = n (z r k)
      rw [en,ht,map_mul,bm,hs,bu,mul_assoc,mul_comm v,hv,mul_one]
  let e : Localization.Away (z r j) ≃ₐ[O] Localization.Away (z j r) :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom E B eb be) ec
  have hsat : Ideal.map θ (H r) = Ideal.map m (H j) := by
    apply le_antisymm
    · exact overlapSatLe (z j r) θ (c r π) (z r i) (c j π) (z j i) u hu hp (ht i)
    · have rev : Ideal.map φ (H j) ≤ Ideal.map n (H r) :=
        overlapSatLe (z r j) φ (c j π) (z j i) (c r π) (z r i) v hv hq (hs i)
      have heφ : E.comp φ = m := by
        apply RingHom.ext
        intro a
        change E (φ a) = m a
        rw [← bm]
        exact DFunLike.congr_fun eb (m a)
      have h := Ideal.map_mono (f := E) rev
      rw [Ideal.map_map,Ideal.map_map,heφ,show E.comp n = θ from RingHom.ext en] at h
      exact h
  refine ⟨u,v,θ,φ,e,hu,hv,ht,hs,en,bm,e.symm_apply_apply,e.apply_symm_apply,hsat,?_⟩
  change Ideal.map E (Ideal.map n (H r)) = _
  rw [Ideal.map_map,show E.comp n = θ from RingHom.ext en,hsat]


private theorem overlapDiagonal {O I E : Type} [CommRing O] [Field E] (coeffMap : O →+* E)
    (T : I → Set (I → E)) (h : ∀ l, ∀ v : T l, v.val l = 1) (l : I) :
    let C := ⨅ v : T l, RingHom.ker (n7_chart_map coeffMap v.val)
    Ideal.Quotient.mk C (MvPolynomial.X l) = 1 := by
  intro C
  apply sub_eq_zero.mp
  rw [← (Ideal.Quotient.mk C).map_one, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  unfold C
  apply Ideal.mem_iInf.mpr
  intro x
  apply RingHom.mem_ker.mpr
  simp [n7_chart_map,h l x]

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullOverlapEquiv {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j r i : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := fun i : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) i),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) i h k}
    let C := fun i : I => ⨅ v : T i, RingHom.ker (n7_chart_map coeffMap v.val)
    N7FullOverlapAgreement C π j r i := by
  intro O coeffMap T C
  have self (l : I) (x : T l) : x.val l = 1 := by
    obtain ⟨Q,hq,hx⟩ := x.property
    exact (hx l).trans (affineCoord_self _ l hq)
  exact overlapFromTransitions C π j r i (overlapDiagonal coeffMap T self)
    (n7FullOverlapMap M π A f hproj j r) (n7FullOverlapMap M π A f hproj r j)

#print axioms n7FullOverlapEquiv
end
end Q484.PackSeven
