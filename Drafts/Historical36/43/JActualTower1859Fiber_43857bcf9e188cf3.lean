import Q484.Geometry.Milne
import Q484.Rank.PolarKernel
namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K]

theorem tower1859Fiber (A : AbelianVariety K) (h : A.MilneFiniteFlat)
    (n : ℕ) (hn : 0 < n) :
    Finite {x : A.points // n • x = 0} := by
  let f := A.multiplication n
  letI hf : IsFinite f.left := (h n hn).1
  let y := (0 : A.points).toMul.left (IsLocalRing.closedPoint K)
  letI : Finite (f.left ⁻¹' {y}) := (f.left.finite_preimage_singleton y).to_subtype
  let ev : {x : A.points // n • x = 0} → ↥(f.left ⁻¹' {y}) :=
    fun x => ⟨x.val.toMul.left (IsLocalRing.closedPoint K), by
      have hx : Additive.ofMul (x.val.toMul ≫ f) = (0 : A.points) := by
        change Additive.ofMul (x.val.toMul ≫ A.multiplication n) = (0 : A.points)
        rw [A.multiplication_apply, natCast_zsmul]
        exact x.property
      exact congrArg (fun z : A.points => z.toMul.left (IsLocalRing.closedPoint K)) hx⟩
  apply Finite.of_injective ev
  intro x z heq
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact ext_of_apply_closedPoint_eq A.variety.hom (Over.w x.val.toMul)
    (Over.w z.val.toMul) (congrArg Subtype.val heq)

#print axioms tower1859Fiber
end Q484.Curve
