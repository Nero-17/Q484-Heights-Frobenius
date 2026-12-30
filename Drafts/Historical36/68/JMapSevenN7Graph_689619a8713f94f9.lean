import JPackSevenChartRing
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

abbrev n7_graph_pairs (L : Type) [Field L] [Algebra K L] :=
  {P : A.pointsOver L × A.pointsOver L //
    inChart (P.1.toMul.left ≫ f) i ∧ inChart (P.2.toMul.left ≫ f) j ∧
    inChart ((P.1 + P.2).toMul.left ≫ f) r}

def n7_graph_variables (t : I ⊕ (I ⊕ I)) (P : n7_graph_pairs A f i j r L) : L :=
  match t with
  | .inl k => affineCoord (P.val.1.toMul.left ≫ f) i P.property.1 k
  | .inr (.inl k) => affineCoord (P.val.2.toMul.left ≫ f) j P.property.2.1 k
  | .inr (.inr k) => affineCoord ((P.val.1 + P.val.2).toMul.left ≫ f) r P.property.2.2 k

private theorem n7_graph_general {H T : Type} (X : H → T → L) (a b c : H)
    (h : ∀ t, X a t = 1 ∧ X b t = 1 ∧ X c t = 1) :
    let D := RingHom.ker (n7_chart_map (algebraMap K (T → L)) X)
    let q := fun t => Ideal.Quotient.mk D (MvPolynomial.X t)
    Function.Surjective (MvPolynomial.aeval (R := K) q) ∧
    ∃ F : (MvPolynomial H K ⧸ D) →+* (T → L),
      Function.Injective F ∧ (∀ t, F (q t) = X t) ∧
      (∀ P, F (q a) P = 1 ∧ F (q b) P = 1 ∧ F (q c) P = 1) := by
  intro D q
  let v := algebraMap K (T → L)
  refine ⟨n7_graph_generation D,n7_chart_inclusion v X,n7_chart_injective v X,
    n7_chart_coordinate v X,?_⟩
  intro P
  change n7_chart_inclusion v X (q a) P = 1 ∧ n7_chart_inclusion v X (q b) P = 1 ∧
    n7_chart_inclusion v X (q c) P = 1
  have he (t : H) : n7_chart_inclusion v X (q t) = X t := n7_chart_coordinate v X t
  rw [he,he,he]
  exact h P

theorem n7_graph_coordinate_quotient (L : Type) [Field L] [Algebra K L] :
    let X := n7_graph_variables (L := L) A f i j r
    let D := RingHom.ker (n7_chart_map (algebraMap K (n7_graph_pairs A f i j r L → L)) X)
    let q := fun t => Ideal.Quotient.mk D (MvPolynomial.X t)
    Function.Surjective (MvPolynomial.aeval (R := K) q) ∧
    ∃ F : (MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ D) →+* (n7_graph_pairs A f i j r L → L),
      Function.Injective F ∧ (∀ t, F (q t) = X t) ∧
      (∀ P, F (q (.inl i)) P = 1 ∧ F (q (.inr (.inl j))) P = 1 ∧
        F (q (.inr (.inr r))) P = 1) := by
  apply n7_graph_general (K := K) (n7_graph_variables (L := L) A f i j r)
    (.inl i) (.inr (.inl j)) (.inr (.inr r))
  intro P
  exact ⟨affineCoord_self _ _ P.property.1,affineCoord_self _ _ P.property.2.1,
    affineCoord_self _ _ P.property.2.2⟩

end
end Q484.PackSeven
