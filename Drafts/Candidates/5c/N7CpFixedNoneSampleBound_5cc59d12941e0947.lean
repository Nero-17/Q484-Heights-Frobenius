import Q484.Main.CommonChart
import Q484.Main.SampledModelBound
import Q484.Readout.ScaledLetterBound
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Projection Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.PositiveSection Q484.Local Q484.AddChange
open scoped CategoryTheory.MonObj NumberField Classical
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
theorem n7CpFixedNoneSampleBound :
∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (projective : ProjectiveEmbedding A)
    (hggk : GGKComparison (K := K) A)
    (fw : ∀ {m : ℕ} (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m), letI := Q484.Geometry.sectionAlgebra (A := A.variety) (u ⁻¹ᵁ U K i); ∀ q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i),
                     Q484.ChartFull.characterSection84 E u i q),
    ∃ (m : ℕ) (f : A.variety.left ⟶ space (Veronese.Coord (Fin m)) K),
      IsClosedImmersion f ∧ f ≫ projection (Veronese.Coord (Fin m)) K = A.variety.hom ∧
      Nonempty (f ⁻¹ᵁ U K none) ∧
      ∃ (Z : E.total.left.Opens) (ρ : Type) (_ : Fintype ρ) (Y : ρ → Γ(E.total.left,Z)),
        E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z ∧ IsAffineOpen Z ∧
        Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,Z) ρ _ _
          (sectionAlgebra (A := E.total) Z) Y) ∧
        ∀ (P : E.points) (r : ℤ) (hx : pointSupport E.total (r • P).toMul ∈ Z)
          {d : ℕ} (params : E.parameters (Fin d)) (good : chartGood params),
          sampledModelBound (receivingRegular E Z Y hx) params good P := by
  intro K _ _ _ A E projective hggk fw
  obtain ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne⟩ := common_chart E projective
  refine ⟨m, f, closed, hf, hne, E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
    (Fin a ⊕ Fin b ⊕ Unit) ⊕ Fin E.degree, inferInstance,
    totalCoords E hV δ s hs (localizedFamily δ t₀ w), ?_, haff, hall, ?_⟩
  · rw [hopen]
  intro P r hx n c good
  intro period exp hexp onto ker mark scale aux hscale k hk
  have solved := scaledLetterBound E period exp hexp onto ker u i he hm q happ s hs (fw u i q)
    δ t₀ w hbounds hx haff hall c good f hf none hopen P (silvermanHeight_of_ggk hggk)
    mark hscale hk
  obtain ⟨D₀,d,P₀,Q₀,u,hP₀,hQ₀,hu,H,hH,A₀,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c₀,a₂,a₁,C₀,C₁,hC₀,hC₁,choose⟩ := solved
  refine ⟨D₀,d,P₀,Q₀,u,hP₀,hQ₀,hu,H,hH,A₀,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c₀,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [choose] with b' hb'
  intro R α β hα hβ M₂
  obtain ⟨C₂,hC₂,run⟩ := hb' α β hα hβ
  refine ⟨C₂,hC₂,?_⟩
  filter_upwards [run] with j hj
  obtain ⟨hr,hr',hW',hN,hη,hη',levels⟩ := hj
  refine ⟨hr,hr',hW',hN,hη,hη',?_⟩
  intro hn'
  obtain ⟨bad,hbad,level⟩ := levels
  refine ⟨bad,hbad,?_⟩
  intro F Ω' _ _ _ _ _ _ _ _ _ Q labels inj sur fixed point vals eq
  unfold levelSamplingBound
  intro t g' l' i' e'
  exact level (Ω := Ω') Q labels inj sur fixed point vals i' e' eq

end Q484.Main
