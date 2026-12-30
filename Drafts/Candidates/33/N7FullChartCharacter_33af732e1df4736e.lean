import Q484.Main.ChartLetters
import Q484.Geometry.ReceivingRegular
import Q484.Projection.GGKComparison
import Q484.Readout.ProjectiveCharacter
import Q484.Spread.ChartGood
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Spread Q484.AddChange Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

theorem n7FullChartCharacter : ∀ {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    {n : ℕ} (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (hggk : GGKComparison (K := K) A)
    (P : E.points)
    (V : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → E.total.left.Opens)
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type} [∀ i, Fintype (S i)]
    (X : ∀ i, S i → Γ(E.total.left,V i))
    (r : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℤ)
    (hx : ∀ i, pointSupport E.total (r i • P).toMul ∈ V i)
    (hcharts : ∀ i, let C := receivingRegular E (V i) (X i) (hx i)
      IsAffineOpen C.U ∧ E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val) = C.U ∧
      (letI := (sectionConstants C).toAlgebra
       ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial (S i) K, MvPolynomial.aeval C.coord p = s)),
    ∃ good : chartGood c, ∀ i, characterControl (receivingRegular E (V i) (X i) (hx i)) c good P := by
  intro K _ _ A E I _ f _ hf n c hc hggk P V S _ X r hx hcharts
  have good : chartGood c := ⟨hc.1, hc.2⟩
  have hsil := silvermanHeight_of_ggk hggk
  refine ⟨good, ?_⟩
  intro i
  obtain ⟨haff, hbase, gen⟩ := hcharts i
  exact projectiveCharacter (receivingRegular E (V i) (X i) (hx i))
    haff c good gen f hf i.val hbase P hsil

end Q484.Main
