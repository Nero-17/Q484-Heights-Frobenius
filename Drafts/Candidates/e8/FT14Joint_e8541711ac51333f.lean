import N14ActualCDJoint
import Q484.Mixed.Divisible
import Q484.Mixed.Kummer

namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

theorem n14ActualJointProjection {K T : Type} [Field K] [Fintype T]
    {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left]
    (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (M : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) M.1).toMul))
    (u : Kˣ) (a : T → Kˣ) (v : T → ℤ) (e k : ℕ) (hk : 0 < k)
    (hv : ∀ i, u ^ v i ∈ Subgroup.zpowers u)
    (hind : ∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈
      (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0)
    (units : M.2.toMul = fun i => (a i ^ e / u ^ v i) ^ k)
    (r : ℕ) (hr : 0 < r) {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (cd : ∃ c : ℕ, 0 < c ∧ SchemeRemond E T (r • M.1, r • M.2) c Ω) :
    ∃ c : ℕ, 0 < c ∧ ∀ N ℓ : ℕ, 0 < N → ℓ.Prime → ℓ ∣ N → ¬ ℓ ∣ c →
      ∀ q : productPoints A T Ω,
        N • q = extendMarked A T (E.project (fieldSource K) (r • M.1), r • M.2) →
      ∀ z : productPoints A T Ω, ℓ • z = 0 →
      ∃ σ : Ω ≃ₐ[K] Ω, ∃ t : productPoints A T Ω, N • t = 0 ∧
        act A T σ q = q + c • t ∧ (N / ℓ) • (act A T σ q - q) = z ∧
        (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y ∧
          ∀ j : ℕ, act A T σ (j • q + y) = j • q + (y + j • (c • t))) ∧
        (Nonempty T → ∀ ζ : Ωˣ, ζ ^ N = 1 → σ (ζ : Ω) = (ζ : Ω)) := by
  obtain ⟨c,hc,_,joint⟩ := n14ActualCDJoint E milne M dense u a v e k hk hv hind units r hr cd
  refine ⟨c,hc,?_⟩
  intro N ℓ hN hp hd good q hq z hz
  obtain ⟨b,hb,hcb⟩ := Q484.Criterion.kummer_coprime
    (hp.coprime_iff_not_dvd.mpr good).symm z hz
  obtain ⟨t,ht⟩ := productPoints_divisible A T milne (N / ℓ)
    (Nat.div_pos (Nat.le_of_dvd hN hd) hp.pos) b
  have htN : N • t = 0 :=
    (Q484.Criterion.kummer_division hd t).symm.trans (by rw [ht,hb])
  obtain ⟨σ,shift,fixed,roots,_⟩ := joint N hN q hq
    {y : productPoints A T Ω // N • y = 0} (fun y => y.val) (fun y => y.property) t htN
  refine ⟨σ,t,htN,shift,?_,?_,roots⟩
  · rw [shift,add_sub_cancel_left,smul_comm (N / ℓ) c t,ht,hcb]
  · intro y hy
    have fy : act A T σ y = y := (fixed ⟨y,hy⟩).1
    refine ⟨fy,?_⟩
    intro j
    rw [map_add,map_nsmul,shift,fy,nsmul_add]
    ac_rfl

#print axioms n14ActualJointProjection
end Q484.Mixed
