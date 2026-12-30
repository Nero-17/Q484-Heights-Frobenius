import AtlasN6ScalarJoin
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
attribute [local instance] FractionRing.liftAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4500000
theorem atlasN6TraceFamilyActual : ∀ {K I : Type} [Field K] [CharZero K] {g : ℕ}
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
        e.app (U K i) (chartEquiv K i (specialize K i (s j))))
    {T : Type} [Fintype T] (z : T → Γ(Y.left, e ⁻¹ᵁ U K i)),
    let q := (n6ChartTransport first).toRingHom.comp ((π.app (U K none)).hom.comp
      ((chartEquiv K none).toRingHom.comp (renameEquiv K (n6ChartIndex g)).toRingEquiv.toRingHom))
    let t := fun j => q (MvPolynomial.X j)
    let B := Γ(Y.left, e ⁻¹ᵁ U K i)
    ∃ (n : ℕ) (w : Fin n → B) (A₀ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin g) K))
      (a : ℕ) (P : Fin n → MvPolynomial I K)
      (hw : ∀ j, (P j).IsHomogeneous a ∧
        e.app (U K i) (chartEquiv K i (specialize K i (P j))) = w j),
      A₀.det ≠ 0 ∧ q A₀.det ≠ 0 ∧
      (letI := q.toAlgebra
       letI := (q.comp (algebraMap K (MvPolynomial (Fin g) K))).toAlgebra
       SectionBounds K z t w (q A₀.det)) ∧
      (letI := sectionAlgebra (A := Y) (e ⁻¹ᵁ U K i)
       ∃ iso : (Y.left.basicOpen (q A₀.det)).toScheme ≅ Spec (.of (Localization.Away (q A₀.det))),
         iso.inv ≫ (Y.left.basicOpen (q A₀.det)).ι ≫ Y.hom =
           Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away (q A₀.det))))) ∧
      ∀ {S : Type} (pull : {p : MvPolynomial I K // p.IsHomogeneous a} → S)
        (triv : S → B)
        (formula : ∀ p, triv (pull p) =
          e.app (U K i) (chartEquiv K i (specialize K i p.val))),
    letI := sectionAlgebra (A := Y) (e ⁻¹ᵁ U K i)
    ∃ W : Fin n → S, (∀ j, W j = pull ⟨P j,(hw j).1⟩) ∧ (∀ j, triv (W j) = w j) ∧
      Function.Surjective (aeval (R := K) (Sum.elim
        (fun j => algebraMap B (Localization.Away (q A₀.det)) (t j))
        (Sum.elim (fun j => algebraMap B (Localization.Away (q A₀.det)) (triv (W j)))
          (fun _ : Unit => IsLocalization.Away.invSelf (q A₀.det))))) := by
  intro K I _ _ g Y π e _ i he hπ first hV _ _ inj fin s linear T _ z q t B
  obtain ⟨hdom, hi, hf, _, _⟩ :=
    atlasN6TransportActual Y π e i he hπ first hV inj fin s linear
  letI : IsDomain B := hdom
  obtain ⟨n, b, w, A₀, _, hd, _, hδ, ⟨a, P, hw⟩, hsurj, hbounds⟩ :=
    n6ChartTraceBasis e i q hi hf t (fun _ => rfl) z
  refine ⟨n, w, A₀, a, P, hw, hd, hδ, hbounds,
    atlasN6LocalizedSpecActual Y π e i he hπ first hV (q A₀.det), ?_⟩
  intro S pull triv formula
  exact atlasN6FamilyActual Y π e i he hπ first hV P w hw pull triv formula A₀ hsurj

end Q484.Projection
