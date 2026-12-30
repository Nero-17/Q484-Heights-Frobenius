import JMapSevenN6ChartScalarCompatibility
import JMapSevenN6ChartConjugateSpec
import JMapSevenN6ChartLocalizedFamily

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4500000

theorem atlasN6LocalizedSpecActual {K I : Type} [Field K] {g : ℕ}
    (Y : Over (Spec (.of K))) (π : Y.left ⟶ space (Option (Fin g)) K)
    (e : Y.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (he : e ≫ projection I K = Y.hom)
    (hπ : π ≫ projection (Option (Fin g)) K = Y.hom)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (hV : IsAffineOpen (e ⁻¹ᵁ U K i))
    (δ : Γ(Y.left,e ⁻¹ᵁ U K i)) :
    letI := sectionAlgebra (A := Y) (e ⁻¹ᵁ U K i)
    ∃ iso : (Y.left.basicOpen δ).toScheme ≅ Spec (.of (Localization.Away δ)),
      iso.inv ≫ (Y.left.basicOpen δ).ι ≫ Y.hom =
        Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away δ))) := by
  letI := sectionAlgebra (A := Y) (e ⁻¹ᵁ U K i)
  exact n6_localized_spec_over hV Y.hom
    (n6ChartScalarCompatibility Y π e i he hπ first hV).1 δ

theorem atlasN6TransportActual {K I : Type} [Field K] {g : ℕ}
    (Y : Over (Spec (.of K))) (π : Y.left ⟶ space (Option (Fin g)) K)
    (e : Y.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (he : e ≫ projection I K = Y.hom)
    (hπ : π ≫ projection (Option (Fin g)) K = Y.hom)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (hV : IsAffineOpen (e ⁻¹ᵁ U K i))
    [IsIntegral Y.left] [Nonempty (e ⁻¹ᵁ U K i)]
    (inj : Function.Injective (π.app (U K none)).hom)
    (fin : (π.app (U K none)).hom.Finite)
    (s : Fin g → MvPolynomial I K)
    (linear : ∀ j, n6ChartTransport first
      (π.app (U K none) (sectionEquiv K none (ratio K none (some j)))) =
        e.app (U K i) (chartEquiv K i (specialize K i (s j)))) :
    let q := (n6ChartTransport first).toRingHom.comp ((π.app (U K none)).hom.comp
      ((chartEquiv K none).toRingHom.comp (renameEquiv K (n6ChartIndex g)).toRingEquiv.toRingHom))
    IsDomain Γ(Y.left,e ⁻¹ᵁ U K i) ∧ Function.Injective q ∧ q.Finite ∧
      ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ Y.hom =
        Spec.map (CommRingCat.ofHom (q.comp C)) ∧
      ∀ j, q (MvPolynomial.X j) = e.app (U K i) (chartEquiv K i (specialize K i (s j))) := by
  exact n6ChartAlgebraTransport Y π e i he first inj fin s linear
    (n6ChartScalarCompatibility Y π e i he hπ first hV).2.1

theorem atlasN6FamilyActual {K I : Type} [Field K] {g : ℕ}
    (Y : Over (Spec (.of K))) (π : Y.left ⟶ space (Option (Fin g)) K)
    (e : Y.left ⟶ space I K) [IsClosedImmersion e] (i : I)
    (he : e ≫ projection I K = Y.hom)
    (hπ : π ≫ projection (Option (Fin g)) K = Y.hom)
    (first : π ⁻¹ᵁ U K none = e ⁻¹ᵁ U K i)
    (hV : IsAffineOpen (e ⁻¹ᵁ U K i))
    {n a : ℕ} (P : Fin n → MvPolynomial I K)
    (w : Fin n → Γ(Y.left, e ⁻¹ᵁ U K i))
    (hw : ∀ j, (P j).IsHomogeneous a ∧
      e.app (U K i) (chartEquiv K i (specialize K i (P j))) = w j)
    {S : Type} (pull : {p : MvPolynomial I K // p.IsHomogeneous a} → S)
    (triv : S → Γ(Y.left, e ⁻¹ᵁ U K i))
    (formula : ∀ p, triv (pull p) =
      e.app (U K i) (chartEquiv K i (specialize K i p.val)))
    (A₀ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin g) K)) :
    let q := (n6ChartTransport first).toRingHom.comp ((π.app (U K none)).hom.comp
      ((chartEquiv K none).toRingHom.comp (renameEquiv K (n6ChartIndex g)).toRingEquiv.toRingHom))
    let t := fun j => q (MvPolynomial.X j)
    let B := Γ(Y.left, e ⁻¹ᵁ U K i)
    (letI := q.toAlgebra
            letI := (q.comp (algebraMap K (MvPolynomial (Fin g) K))).toAlgebra
            Function.Surjective (localizedGenerators (Fin g) K w (q A₀.det))) →
    letI := sectionAlgebra (A := Y) (e ⁻¹ᵁ U K i)
    ∃ W : Fin n → S, (∀ j, W j = pull ⟨P j,(hw j).1⟩) ∧ (∀ j, triv (W j) = w j) ∧
      Function.Surjective (aeval (R := K) (Sum.elim
        (fun j => algebraMap B (Localization.Away (q A₀.det)) (t j))
        (Sum.elim (fun j => algebraMap B (Localization.Away (q A₀.det)) (triv (W j)))
          (fun _ : Unit => IsLocalization.Away.invSelf (q A₀.det))))) := by
  intro q t B surj
  exact n6ChartLocalizedFamily e i P w hw pull triv formula q t (fun _ => rfl) A₀
    (sectionAlgebra (A := Y) (e ⁻¹ᵁ U K i))
    (n6ChartScalarCompatibility Y π e i he hπ first hV).2.2 surj

end Q484.Projection
