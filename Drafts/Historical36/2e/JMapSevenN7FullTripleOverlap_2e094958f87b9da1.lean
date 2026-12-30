import JMapSevenN7FullOverlapMap

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192

section Rings
variable {O I : Type} [CommRing O] (C : I → Ideal (MvPolynomial I O))
    (π : O)

abbrev n7TRing (i : I) := MvPolynomial I O ⧸ C i
def n7TZ (i k : I) : n7TRing C i := Ideal.Quotient.mk (C i) (MvPolynomial.X k)
def n7TC (i : I) : O →+* n7TRing C i :=
  (Ideal.Quotient.mk (C i)).comp MvPolynomial.C

def N7PairData (i j : I) : Prop :=
  let m := algebraMap (n7TRing C i) (Localization.Away (n7TZ C i j))
  ∃ (u : Localization.Away (n7TZ C i j))
    (θ : n7TRing C j →+* Localization.Away (n7TZ C i j)),
    m (n7TZ C i j) * u = 1 ∧
    (∀ k, θ (n7TZ C j k) = m (n7TZ C i k) * u) ∧
    θ.comp (n7TC C j) = m.comp (n7TC C i) ∧ θ (n7TC C j π) = m (n7TC C i π)

/-- The arrow factors through the actual pairwise localization. -/
def N7TripleArrow {B : Type} [CommRing B] (i j : I)
    (b : n7TRing C i →+* B) (a : n7TRing C j →+* B) : Prop :=
  let m := algebraMap (n7TRing C i) (Localization.Away (n7TZ C i j))
  (∃ (u : Localization.Away (n7TZ C i j))
      (θ : n7TRing C j →+* Localization.Away (n7TZ C i j))
      (l : Localization.Away (n7TZ C i j) →+* B),
      m (n7TZ C i j) * u = 1 ∧
      (∀ k, θ (n7TZ C j k) = m (n7TZ C i k) * u) ∧
      θ.comp (n7TC C j) = m.comp (n7TC C i) ∧ θ (n7TC C j π) = m (n7TC C i π) ∧
      l.comp m = b ∧ a = l.comp θ) ∧
  (∀ k, a (n7TZ C j k) * b (n7TZ C i j) = b (n7TZ C i k)) ∧
  a.comp (n7TC C j) = b.comp (n7TC C i) ∧ a (n7TC C j π) = b (n7TC C i π)

private theorem n7MakeArrow {B : Type} [CommRing B] (i j : I)
    (b : n7TRing C i →+* B) (h : IsUnit (b (n7TZ C i j)))
    (pair : N7PairData C π i j) :
    ∃ a : n7TRing C j →+* B, N7TripleArrow C π i j b a := by
  let m := algebraMap (n7TRing C i) (Localization.Away (n7TZ C i j))
  obtain ⟨u,θ,hu,hz,hc,hπ⟩ := pair
  let l : Localization.Away (n7TZ C i j) →+* B := IsLocalization.Away.lift _ h
  have hl (x) : l (m x) = b x := IsLocalization.Away.lift_eq _ h x
  have left : l.comp m = b := RingHom.ext hl
  refine ⟨l.comp θ,⟨u,θ,l,hu,hz,hc,hπ,left,rfl⟩,?_,?_,?_⟩
  · intro k
    have inv : b (n7TZ C i j) * l u = 1 := by
      rw [← hl, ← map_mul, hu, map_one]
    change l (θ (n7TZ C j k)) * b (n7TZ C i j) = _
    rw [hz,map_mul,hl,mul_assoc,mul_comm (l u),inv,mul_one]
  · apply RingHom.ext
    intro x
    have hcx : θ (n7TC C j x) = m (n7TC C i x) := DFunLike.congr_fun hc x
    exact (congrArg l hcx).trans (hl _)
  · exact (congrArg l hπ).trans (hl _)

private theorem n7TRingExt {B : Type} [CommRing B] (s : I)
    (a b : n7TRing C s →+* B) (hc : a.comp (n7TC C s) = b.comp (n7TC C s))
    (hz : ∀ k, a (n7TZ C s k) = b (n7TZ C s k)) : a = b := by
  have h : a.comp (Ideal.Quotient.mk (C s)) = b.comp (Ideal.Quotient.mk (C s)) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      exact DFunLike.congr_fun hc x
    · exact hz
  apply RingHom.ext
  intro x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun h q

def N7FullTriangle (j r s : I) : Prop :=
  let B := Localization.Away (n7TZ C j r * n7TZ C j s)
  let βj := algebraMap (n7TRing C j) B
  let d := n7TZ C s j * n7TZ C s r
  let m := algebraMap (n7TRing C s) (Localization.Away d)
  ∃ (βr : n7TRing C r →+* B) (direct via : n7TRing C s →+* B),
    N7TripleArrow C π j r βj βr ∧
    N7TripleArrow C π j s βj direct ∧
    N7TripleArrow C π r s βr via ∧
    via = direct ∧ IsUnit (direct d) ∧ IsUnit (via d) ∧
    ∃ (direct' via' : Localization.Away d →+* B),
      direct'.comp m = direct ∧ via'.comp m = via ∧ via' = direct'

private theorem n7GlueTriangle (j r s : I) (jj : n7TZ C j j = 1)
    (jr : N7PairData C π j r) (js : N7PairData C π j s) (rs : N7PairData C π r s) :
    N7FullTriangle C π j r s := by
  intro B βj d m
  have both : IsUnit (βj (n7TZ C j r) * βj (n7TZ C j s)) := by
    rw [← map_mul]
    exact IsLocalization.map_units B
      (⟨n7TZ C j r * n7TZ C j s,1,pow_one _⟩ : Submonoid.powers (n7TZ C j r * n7TZ C j s))
  have ur := isUnit_of_mul_isUnit_left both
  have us := isUnit_of_mul_isUnit_right both
  obtain ⟨βr,hr⟩ := n7MakeArrow C π j r βj ur jr
  obtain ⟨direct,hs⟩ := n7MakeArrow C π j s βj us js
  have urs : IsUnit (βr (n7TZ C r s)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (βr (n7TZ C r s) * βj (n7TZ C j r)) by
      rw [hr.2.1 s]; exact us)
  obtain ⟨via,hv⟩ := n7MakeArrow C π r s βr urs rs
  have same : via = direct := by
    apply n7TRingExt C s
    · exact (hv.2.2.1.trans hr.2.2.1).trans hs.2.2.1.symm
    · intro k
      apply us.mul_right_cancel
      rw [hs.2.1 k, ← hr.2.1 s, ← mul_assoc, hv.2.1 k, hr.2.1 k]
  have unit (k) (hk : IsUnit (βj (n7TZ C j k))) : IsUnit (direct (n7TZ C s k)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (direct (n7TZ C s k) * βj (n7TZ C j s)) by
      rw [hs.2.1 k]; exact hk)
  have ud : IsUnit (direct d) := by
    unfold d
    rw [map_mul]
    exact (unit j (by rw [jj,map_one]; exact isUnit_one)).mul (unit r ur)
  have uv : IsUnit (via d) := by rw [same]; exact ud
  let direct' : Localization.Away d →+* B := IsLocalization.Away.lift d ud
  let via' : Localization.Away d →+* B := IsLocalization.Away.lift d uv
  have ed : direct'.comp m = direct := RingHom.ext fun x => IsLocalization.Away.lift_eq d ud x
  have ev : via'.comp m = via := RingHom.ext fun x => IsLocalization.Away.lift_eq d uv x
  refine ⟨βr,direct,via,hr,hs,hv,same,ud,uv,direct',via',ed,ev,?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  exact (ev.trans same).trans ed.symm
end Rings

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullTripleOverlap {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j r s : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := fun i : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) i),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) i h k}
    let C := fun i : I => ⨅ v : T i, RingHom.ker (n7_chart_map coeffMap v.val)
    N7FullTriangle C π j r s := by
  intro O coeffMap T C
  have jj : n7TZ C j j = 1 := by
    have eq : Ideal.Quotient.mk (C j) (MvPolynomial.X j - 1) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      unfold C
      apply Ideal.mem_iInf.mpr
      intro v
      apply RingHom.mem_ker.mpr
      obtain ⟨Q,hj,hv⟩ := v.property
      have one : v.val j = 1 := (hv j).trans (affineCoord_self _ j hj)
      rw [map_sub,map_one,sub_eq_zero]
      simp [n7_chart_map,one]
    rw [map_sub,map_one,sub_eq_zero] at eq
    exact eq
  have jr : N7PairData C π j r := n7FullOverlapMap M π A f hproj j r
  have js : N7PairData C π j s := n7FullOverlapMap M π A f hproj j s
  have rs : N7PairData C π r s := n7FullOverlapMap M π A f hproj r s
  exact n7GlueTriangle C π j r s jj jr js rs

#print axioms n7FullTripleOverlap
end
end Q484.PackSeven
