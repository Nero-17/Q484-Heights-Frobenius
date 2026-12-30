import FT14Joint
import FT14PrimeLift

namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

theorem n14ActualPrimeLift {K T : Type} [Field K] [Fintype T]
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
    ∃ bound : ℕ, 0 < bound ∧ ∀ N : ℕ, 0 < N →
      ∃ H : Subgroup (Ω ≃ₐ[K] Ω),
        (∀ g : Ω ≃ₐ[K] Ω, g ∈ H ↔ ∀ y : productPoints A T Ω, N • y = 0 → act A T g y = y) ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → bound < ℓ →
          ∀ q : productPoints A T Ω,
            N • q = extendMarked A T (E.project (fieldSource K) (r • M.1), r • M.2) →
            Set.range (fun g : H => (N / ℓ) • (act A T g.val q - q)) =
              {z : productPoints A T Ω | ℓ • z = 0} := by
  refine n14PrimeLift (act (L := Ω) A T)
    (extendMarked A T (E.project (fieldSource K) (r • M.1), r • M.2))
    ?_ ?_ (fun g => act_marked A T g _) ?_
  · intro y
    apply Prod.ext
    · exact one_smul (Ω ≃ₐ[K] Ω) y.1
    · apply Additive.toMul.injective
      funext i
      apply Units.ext
      rfl
  · intro g h y
    apply Prod.ext
    · exact mul_smul g h y.1
    · apply Additive.toMul.injective
      funext i
      apply Units.ext
      rfl
  · obtain ⟨c,hc,joint⟩ :=
      n14ActualJointProjection E milne M dense u a v e k hk hv hind units r hr cd
    refine ⟨c,hc,?_⟩
    intro N ℓ hN hp hd good q hq z hz
    obtain ⟨g,_,_,_,projected,fixed,_⟩ := joint N ℓ hN hp hd good q hq z hz
    exact ⟨g,projected,fun y hy => (fixed y hy).1⟩

#print axioms n14ActualPrimeLift
end Q484.Mixed
