import Q484.Tubes.AmbientLabel
import Q484.Tubes.ProjectivePull
import Q484.Geometry.SectionPullValue
import Q484.Geometry.AffineEval
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Q484.Geometry Q484.Readout Q484.TangentBase Q484.Arch Q484.Tubes
open scoped CategoryTheory.MonObj Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem Q484.Tubes.atlasN6CutoffPull {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (V : A.variety.left.Opens) :
    letI : Algebra K Γ(A.variety.left,V) := sectionAlgebra V
    ∀ (φ : Γ(A.variety.left,V) →ₐ[K] ℂ) (x : fieldRows E.total ℂ),
      (x.toMul ≫ E.projection).left (⊥ : PrimeSpectrum ℂ) ∈ V →
      ∃ p : (Fin n → ℂ) → Γ(A.variety.left,V) →ₐ[K] ℂ,
        (∀ w (hw : ((x + exp (t.symm w)).toMul ≫ E.projection).left (⊥ : PrimeSpectrum ℂ) ∈ V),
          p w = ambientEval V ((x + exp (t.symm w)).toMul ≫ E.projection) hw) ∧
        (∀ w, ((x + exp (t.symm w)).toMul ≫ E.projection).left (⊥ : PrimeSpectrum ℂ) ∉ V →
          p w = φ) ∧
        ∀ u, AnalyticAt ℂ (fun w => p w u) 0 := by
  classical
  intro φ x hx
  letI : Algebra K Γ(A.variety.left,V) := sectionAlgebra V
  let F : (ambientBase E.total ℂ).left ⟶ A.variety.left :=
    pullback.fst E.total.hom (fieldSpecMap K ℂ) ≫ E.projection.left
  have proj (y : fieldRows E.total ℂ) :
      (ambientBasePoint y.toMul).left ≫ F = (y.toMul ≫ E.projection).left := by
    change (ambientBasePoint y.toMul).left ≫ F = y.toMul.left ≫ E.projection.left
    unfold F
    rw [← Category.assoc, ambientBasePoint_fst]
  have h0 : pointSupport _ (ambientBasePoint x.toMul) ∈ F ⁻¹ᵁ V := by
    change ((ambientBasePoint x.toMul).left ≫ F) (⊥ : PrimeSpectrum ℂ) ∈ V
    rwa [proj]
  let p : (Fin n → ℂ) → Γ(A.variety.left,V) →ₐ[K] ℂ := fun w =>
    if hw : ((x + exp (t.symm w)).toMul ≫ E.projection).left (⊥ : PrimeSpectrum ℂ) ∈ V
    then ambientEval V ((x + exp (t.symm w)).toMul ≫ E.projection) hw else φ
  have onChart (w : Fin n → ℂ)
      (hw : ((x + exp (t.symm w)).toMul ≫ E.projection).left (⊥ : PrimeSpectrum ℂ) ∈ V) :
      p w = ambientEval V ((x + exp (t.symm w)).toMul ≫ E.projection) hw := by
    unfold p
    rw [dif_pos hw]
  refine ⟨p, onChart, ?_, ?_⟩
  · intro w hw
    unfold p
    rw [dif_neg hw]
  intro u
  obtain ⟨f, hf, he⟩ := Q484.Tubes.translated_section hexp t (F ⁻¹ᵁ V) (F.app V u) x h0
  apply hf.congr
  filter_upwards [he] with w hw
  obtain ⟨hm, hv⟩ := hw
  have hh : ∃ h : ((ambientBasePoint (x + exp (t.symm w)).toMul).left ≫ F)
      (⊥ : PrimeSpectrum ℂ) ∈ V,
      f w = sectionValue V u ((ambientBasePoint (x + exp (t.symm w)).toMul).left ≫ F) h :=
    ⟨hm, hv.trans (sectionPullValue _ F V u hm)⟩
  rw [proj] at hh
  obtain ⟨h, hh⟩ := hh
  rw [onChart w h, ambientEval_apply]
  exact hh
