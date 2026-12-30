import JPackSevenGraphGeneration
import JPackSevenChartUnit
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) (i j r : I)

def n7_graph_pairs (L : Type) [Field L] [Algebra K L] :=
  {P : A.pointsOver L × A.pointsOver L //
    inChart (P.1.toMul.left ≫ f) i ∧ inChart (P.2.toMul.left ≫ f) j ∧
    inChart ((P.1 + P.2).toMul.left ≫ f) r}

def n7_graph_variables (t : I ⊕ (I ⊕ I)) (P : n7_graph_pairs A f i j r L) : L :=
  match t with
  | .inl k => affineCoord (P.val.1.toMul.left ≫ f) i P.property.1 k
  | .inr (.inl k) => affineCoord (P.val.2.toMul.left ≫ f) j P.property.2.1 k
  | .inr (.inr k) => affineCoord ((P.val.1 + P.val.2).toMul.left ≫ f) r P.property.2.2 k

theorem n7_graph_coordinate_quotient (L : Type) [Field L] [Algebra K L] :
    let X := n7_graph_variables (L := L) A f i j r
    let e := MvPolynomial.aeval (R := K) X
    let D := RingHom.ker e.toRingHom
    let q := fun t => Ideal.Quotient.mk D (MvPolynomial.X t)
    Function.Surjective (MvPolynomial.aeval (R := K) q) ∧
    ∃ F : (MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ D) →+* (n7_graph_pairs A f i j r L → L),
      Function.Injective F ∧ (∀ t, F (q t) = X t) ∧
      (∀ P, F (q (.inl i)) P = 1 ∧ F (q (.inr (.inl j))) P = 1 ∧
        F (q (.inr (.inr r))) P = 1) := by
  intro X e D q
  let F := Ideal.Quotient.lift D e.toRingHom (fun _ h => h)
  have he (t) : F (q t) = X t := by
    change MvPolynomial.aeval (R := K) X (MvPolynomial.X t) = X t
    rw [MvPolynomial.aeval_X]
  refine ⟨n7_graph_generation D,F,?_,he,?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    have hz : F (x - y) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x - y)
    rw [← ha] at hz ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ D from hz)
  · intro P
    rw [he,he,he]
    exact ⟨affineCoord_self _ _ P.property.1,affineCoord_self _ _ P.property.2.1,
      affineCoord_self _ _ P.property.2.2⟩

end
end Q484.PackSeven
