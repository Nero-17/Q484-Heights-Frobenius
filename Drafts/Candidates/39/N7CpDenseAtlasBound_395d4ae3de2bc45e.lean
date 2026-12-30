import N7FullAffineGenerators
import N7CpDenseReceivingCharts
import Q484.Main.SamplingDataBound
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Projection Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.PositiveSection Q484.Local Q484.AddChange
open scoped CategoryTheory.MonObj NumberField Classical
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem n7CpDenseAtlasBound : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A)
    {m : ℕ} (f : A.variety.left ⟶ space (Veronese.Coord (Fin m)) K)
    [IsClosedImmersion f] (hne : Nonempty (f ⁻¹ᵁ U K none))
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (Y : ρ → Γ(E.total.left,Z))
    (hZ : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z) (ha : IsAffineOpen Z)
    (hg : Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,Z) ρ _ _
      (sectionAlgebra (A := E.total) Z) Y))
    (sample : ∀ (P : E.points) (r : ℤ) (hx : pointSupport E.total (r • P).toMul ∈ Z)
      {d : ℕ} (params : E.parameters (Fin d)) (good : chartGood params),
      sampledModelBound (receivingRegular E Z Y hx) params good P),
    let J := {i : Veronese.Coord (Fin m) // Nonempty (f ⁻¹ᵁ U K i)}
    ∃ (V : J → E.total.left.Opens) (S : J → Type) (inst : ∀ i, Fintype (S i))
      (X : ∀ i, S i → Γ(E.total.left,V i)),
      (∀ i, E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val) = V i) ∧
      (∀ i, IsAffineOpen (V i)) ∧
      (∀ i, Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,V i) (S i) _ _
        (sectionAlgebra (A := E.total) (V i)) (X i))) ∧
      ∀ (P : E.points), DenseRange (fun n : ℤ =>
        pointSupport A.variety (n • E.project (fieldSource K) P).toMul) →
        ∃ (r : J → ℤ) (hx : ∀ i, pointSupport E.total (r i • P).toMul ∈ V i),
          letI : ∀ i, Fintype (S i) := inst
          let i₀ : J := ⟨none,hne⟩
          (∀ {d : ℕ} (params : E.parameters (Fin d)) (good : chartGood params),
            sampledModelBound (receivingRegular E (V i₀) (X i₀) (hx i₀)) params good P) ∧
          ∀ i, let C := receivingRegular E (V i) (X i) (hx i)
               ∀ {L : Type} [NontriviallyNormedField L] [Algebra K L] (H : ℝ) (y : E.ambientPoints L),
                 rowBound E (V i) (X i) H y ↔ rowBound E C.U C.coord H y := by
  classical
  intro K _ _ _ A E m f _ hne Z ρ _ Y hZ ha hg sample J
  obtain ⟨gens,hgens⟩ := n7FullAffineGenerators E f
  have localData (i : J) :
      ∃ (V : E.total.left.Opens) (S : Type) (inst : Fintype S)
        (X : S → Γ(E.total.left,V)),
        E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val) = V ∧ IsAffineOpen V ∧
        Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,V) S _ _
          (sectionAlgebra (A := E.total) V) X) ∧
        (i.val = none → ∀ (P : E.points) (r : ℤ)
          (hx : pointSupport E.total (r • P).toMul ∈ V)
          {d : ℕ} (params : E.parameters (Fin d)) (good : chartGood params),
          letI := inst; sampledModelBound (receivingRegular E V X hx) params good P) := by
    by_cases h : i.val = none
    · refine ⟨Z,ρ,inferInstance,Y,?_,ha,hg,fun _ => sample⟩
      rw [h]
      exact hZ
    · exact ⟨E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val),{a // a ∈ gens i},inferInstance,Subtype.val,rfl,
        (hgens i).1,(hgens i).2,fun h' => (h h').elim⟩
  choose V S inst X spec using localData
  letI : ∀ i, Fintype (S i) := inst
  have hV := fun i => (spec i).1
  have haff := fun i => (spec i).2.1
  have gen := fun i => (spec i).2.2.1
  refine ⟨V,S,inst,X,hV,haff,gen,?_⟩
  intro P hd
  obtain ⟨r,hx,charts⟩ := n7CpDenseReceivingCharts E f V hV haff (S := S) X gen P hd
  refine ⟨r,hx,?_⟩
  let i₀ : J := ⟨none,hne⟩
  exact ⟨(spec i₀).2.2.2 rfl P (r i₀) (hx i₀),fun i => (charts i).2.2.2⟩
end Q484.Main
