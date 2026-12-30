import Q484.Geometry.ReceivingRegular
import Q484.Main.SelectedRows
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2200000
theorem n7CpDenseReceivingCharts :
∀ {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    (V : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → E.total.left.Opens)
    (hV : ∀ i, E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val) = V i)
    (haff : ∀ i, IsAffineOpen (V i))
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type} [∀ i, Fintype (S i)]
    (X : ∀ i, S i → Γ(E.total.left,V i))
    (gen : ∀ i, Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,V i) (S i) _ _
      (Q484.Geometry.sectionAlgebra (A := E.total) (V i)) (X i)))
    (P : E.points) (hd : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) P).toMul)),
    ∃ (r : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℤ)
      (hx : ∀ i, pointSupport E.total (r i • P).toMul ∈ V i),
      ∀ i, let C := receivingRegular E (V i) (X i) (hx i); IsAffineOpen C.U ∧ E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val) = C.U ∧
           (letI := (sectionConstants C).toAlgebra
            ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial (S i) K, MvPolynomial.aeval C.coord p = s) ∧
           ∀ {L : Type} [NontriviallyNormedField L] [Algebra K L] (H : ℝ) (y : E.ambientPoints L),
             rowBound E (V i) (X i) H y ↔ rowBound E C.U C.coord H y := by
  intro K _ A E I f V hV haff S _ X gen P hd
  classical
  choose r hr using fun i : {i : I // Nonempty (f ⁻¹ᵁ U K i)} =>
    receiving_multiple E P hd (f ⁻¹ᵁ U K i.val) i.property
  have hx : ∀ i, pointSupport E.total (r i • P).toMul ∈ V i := by
    intro i
    rw [← hV i]
    exact hr i
  refine ⟨r, hx, ?_⟩
  intro i
  exact ⟨haff i, hV i, receivingRegular_gen E (V i) (X i) (hx i) (gen i),
    fun {_} _ _ _ _ => Iff.rfl⟩
end Q484.Main
