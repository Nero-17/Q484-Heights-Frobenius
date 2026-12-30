import Mathlib
import N9SpecifiedSliceDimension
import N9AwayDimensionLower
import N9IntegralAffineParentDimension
import N9ParentSliceDimensionTransfer
import N9PurePrefixDimension
import N9ChartComponentPrime
import N9CutComponentAmbientMax
import N9CutComponentImage
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace Q484.Local
set_option maxHeartbeats 4000000 in
theorem Q484.Local.n9LocalChildDimensionAvoidance :
open AlgebraicGeometry in
∀ (K : Type) [Field K] {X H : Type} [TopologicalSpace X]
    (cut : H → Set X) (W : Set X) (a : ℕ) (fs : List H)
    (η : X) (C : ℕ → X → Finset X) (P : ℕ → Finset X),
    let V := fun n : ℕ => (fs.take n).foldl (fun Y f => Y ∩ cut f) W
    fs.length ≤ a →
    closure ({η} : Set X) = W →
    topologicalKrullDim W = a →
    P 0 = {η} →
    (∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p) →
    (∀ k : Fin fs.length, IsClosed (cut (fs.get k))) →
    (∀ k : Fin fs.length, (V (k.val+1)).Nonempty →
      topologicalKrullDim (V (k.val+1)) ≤ ↑(a - (k.val+1))) →
    (∀ k : Fin fs.length, ∀ p ∈ P k.val, ∀ q ∈ C k.val p,
      let R := closure ({p} : Set X)
      let T := R ∩ cut (fs.get k)
      ∃ E ∈ irreducibleComponents ↥T,
        closure ({q} : Set X) = (Subtype.val : ↥T → X) '' E ∧
        ∃ (B : Scheme.{0}) (π : Quiver.Hom B (Spec (CommRingCat.of K)))
          (j : ↥B → X) (U : B.Opens) (x : ↥U)
          (r : ↥(B.presheaf.obj (Opposite.op U))),
          AlgebraicGeometry.IsIntegral B ∧ LocallyOfFiniteType π ∧
          Topology.IsEmbedding j ∧ Set.range j = R ∧ IsAffineOpen U ∧
          closure ({j x.val} : Set X) = (Subtype.val : ↥T → X) '' E ∧
          ∀ y : ↥B, y ∈ U → (j y ∈ T ↔
            y ∈ B.zeroLocus ({r} : Set ↥(B.presheaf.obj (Opposite.op U))))) →
    (∀ i ≤ fs.length, ∀ p ∈ P i,
      closure ({p} : Set X) ⊆ V i ∧
      ↑(a - i) ≤ topologicalKrullDim (closure ({p} : Set X))) ∧
    ∀ k : Fin fs.length, ∀ p ∈ P k.val,
      ¬ closure ({p} : Set X) ⊆ cut (fs.get k) ∧ p ∉ cut (fs.get k) := by
  intro K _ X H _ cut W a fs η C P V hlen hη hw h0 hnext hc hu charts
  have step (k : Fin fs.length) : V (k.val+1) = V k.val ∩ cut (fs.get k) := by
    unfold V
    rw [List.take_succ_eq_append_getElem k.isLt, List.foldl_append]
    rfl
  have low : ∀ i ≤ fs.length, ∀ p ∈ P i, closure ({p} : Set X) ⊆ V i ∧
      ↑(a - i) ≤ topologicalKrullDim (closure ({p} : Set X)) := by
    intro i
    induction i with
    | zero =>
      intro _ p hp
      rw [h0, Finset.mem_singleton] at hp
      subst p
      rw [hη, Nat.sub_zero, hw]; exact ⟨by simp [V], le_rfl⟩
    | succ i ih =>
      intro hi q hq
      let k : Fin fs.length := ⟨i, hi⟩
      obtain ⟨p,hp,hqp⟩ := (hnext i hi q).mp hq
      obtain ⟨hs,hd⟩ := ih (by omega) p hp
      let R := closure ({p} : Set X)
      let f := fs.get k
      let d := a - (i+1)
      have hR : IsClosed R := isClosed_closure
      have hf : IsClosed (cut f) := hc k
      obtain ⟨E,hE,he,B,π,j,U,x,r,hB,hπ,hj,hrange,hU,hx,hcut⟩ := charts k p hp q hqp
      rw [he]
      constructor
      · rw [step k]
        rintro _ ⟨y,_,rfl⟩
        exact ⟨hs y.property.1,y.property.2⟩
      have hval : IsEmbedding (Subtype.val : ↥(R ∩ cut f : Set X) → X) := IsEmbedding.subtypeVal
      let eq := hval.homeomorphImage E
      rw [← IsHomeomorph.topologicalKrullDim_eq eq eq.isHomeomorph]
      have him := n9CutComponentImage R (cut f) hR hf E hE
      have ht := n9ChartComponentPrime j hj (R ∩ cut f) _ (hR.inter hf) him.2.2.1
        (n9CutComponentAmbientMax _ E hE) hU x hx r hcut
      let A := Γ(B, U)
      letI : IsDomain A := @AlgebraicGeometry.IsIntegral.component_integral B hB U ⟨x⟩
      have htop : U ≤ π ⁻¹ᵁ ⊤ := by simp
      let g := (π.appLE ⊤ U htop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
      letI : Algebra K A := g.toAlgebra
      have hft : g.FiniteType :=
        (π.finiteType_appLE (isAffineOpen_top _) hU htop).comp
          (RingHom.FiniteType.of_surjective _
            (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective)
      letI : Algebra.FiniteType K A := hft
      let φ : PrimeSpectrum A → X := fun z => j (hU.fromSpec z)
      have hφ : IsEmbedding φ := hj.comp hU.fromSpec.isOpenEmbedding.isEmbedding
      refine n9SpecifiedSliceDimension K A R (cut f) hR hf E hE φ hφ r (hU.primeIdealOf x) d
        ht.2.1 ht.2.2 ?_
      intro f₀ hf₀
      refine le_trans ?_ (@n9AwayDimensionLower K A _ _ _ _ _ (hU.primeIdealOf x).asIdeal
        (hU.primeIdealOf x).isPrime f₀ hf₀)
      have hdim : topologicalKrullDim B = ringKrullDim A :=
        (n9IntegralAffineParentDimension K B π U hU x).2
      have hBR : topologicalKrullDim B = topologicalKrullDim (Set.range j) :=
        IsHomeomorph.topologicalKrullDim_eq hj.toHomeomorph hj.toHomeomorph.isHomeomorph
      rw [hrange] at hBR
      rw [← hdim, hBR]
      have ha : a - i = d + 1 := by unfold d; omega
      rw [ha] at hd
      simpa using hd
  refine ⟨low, ?_⟩
  intro k p hp
  obtain ⟨hs,hd⟩ := low k.val k.isLt.le p hp
  have hn : ¬ closure ({p} : Set X) ⊆ cut (fs.get k) := by
    intro h
    have sub : closure ({p} : Set X) ⊆ V (k.val+1) := by
      rw [step k]
      exact Set.subset_inter hs h
    have hle := (hd.trans (IsEmbedding.inclusion sub).isInducing.topologicalKrullDim_le).trans
      (hu k ⟨p, sub (subset_closure (Set.mem_singleton p))⟩)
    have ha : a - (k.val+1) < a - k.val := by have := k.isLt; omega
    exact (not_le_of_gt ha) (by exact_mod_cast hle)
  exact ⟨hn, fun h => hn (closure_minimal (Set.singleton_subset_iff.mpr h) (hc k))⟩
