import Q484.Curve.SectionTwelveFiveBlocks
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 250000

private theorem third45Rows {V : Type} [AddCommGroup V] [Module ℚ V] {m : ℕ}
    (U : Submodule ℚ V) (rows : Fin m → Submodule ℚ V)
    (span : U = ⨆ i, rows i)
    (unique : ∀ y ∈ U, ∃! x : ∀ i, rows i, ∑ i, (x i).val = y) :
    let addRows := fun x : ∀ i, rows i => ∑ i, (x i).val
    Function.Injective addRows ∧ Set.range addRows = (U : Set V) := by
  classical
  let addRows := fun x : ∀ i, rows i => ∑ i, (x i).val
  have sum_mem (x : ∀ i, rows i) : addRows x ∈ U := by
    rw [span]
    unfold addRows
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j => rows j) i) (x i).property
  change Function.Injective addRows ∧ Set.range addRows = (U : Set _)
  constructor
  · intro x z hxz
    exact (unique (addRows z) (sum_mem z)).unique hxz rfl
  · apply Set.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact sum_mem x
    · intro hy
      obtain ⟨x,hx,_⟩ := unique y hy
      exact ⟨x,hx⟩

theorem third45DirectSumDifferential {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] [IsAlgClosed L] {m d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    {D : Type} [DivisionRing D] [CharZero D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (v : Fin m → B.points)
    (main : allPlacesAbelianLogarithm) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (log : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C log)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    [Nontrivial (ℚ ⊗[ℤ] fieldEndRing A F)] [FiniteDimensional ℚ (ℚ ⊗[ℤ] fieldEndRing A F)]
    {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [Module (ℚ ⊗[ℤ] fieldEndRing A F) M] [IsScalarTower ℚ (ℚ ⊗[ℤ] fieldEndRing A F) M]
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (natural : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (x : M),
      period (rationalTensor _ (fieldEnd A F f) • x) =
        (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))).map (algebraMap F ℂ) *ᵥ period x)

    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (simple : modelSimple A B iso)
    {n : ℕ} {σ : Type*} [Fintype σ]
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    ∃ (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
      (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F)),
    (∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩)) ∧
    (d = ∑ s, n * a s) ∧ (finrank ℚ D = Fintype.card σ * n ^ 2) ∧  
    finrank L (Submodule.span L (log '' (Γ : Set A.points))) = ∑ s, n * min (a s) (m*n) ∧
    (∀ x : Fin d → F, (fun i => algebraMap F L (x i)) ∈
      Submodule.span L (log '' (Γ : Set A.points)) ↔
      ∀ s, m*n < a s → simpleProjection a T s x = 0) ∧
    ((∑ s, n * min (a s) (m*n)) = d → logPreimage Γ log L = Set.univ) ∧
    (∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f)))) ∧
    ((∑ s, n * min (a s) (m*n)) < d →
    let S := sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T)
    (∃ inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F),
      Function.Injective inc ∧
      (∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
        inc (rationalTensor _ (fieldEnd B F f)) =
          rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) ∧
      (inc.comp R.symm.toAlgHom).range ≤ S ∧
      (∀ u, u ∈ S ↔ ρ u ∈ Submodule.span F (Set.range fun t : D => ρ (inc (R.symm t)))) ∧
      (∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
        rationalTensor _ (fieldEnd A F f) ∈ S ↔
          Matrix.toLin' (A.trivialExtension.coordinateMatrix C
            (A.trivial_goodParameters C good)
            (C.pull f (MonObj.one_comp (X := fieldSource F) f))) ∈
          Submodule.span F (Set.range fun t : D => ρ (inc (R.symm t))))) ∧
    finrank ℚ U = m * finrank ℚ S.toSubmodule ∧
    U = ⨆ i, LinearMap.range (fieldSigmaRow A S w i) ∧
    let addRows := fun x : ∀ i, LinearMap.range (fieldSigmaRow A S w i) => ∑ i, (x i).val
    Function.Injective addRows ∧ Set.range addRows = (U : Set _)) := by
  classical
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  dsimp only
  intro P hv
  obtain ⟨a,T,ρ,act,hdim,hD,dim,alg,full,deriv,rest⟩ :=
    sectionTwelveFive A B iso R v main C good p hd log hl polar period e he natural ff simple W P hv
  refine ⟨a,T,ρ,act,hdim,hD,dim,alg,full,deriv,?_⟩
  intro hsmall
  obtain ⟨data,rank,span,unique⟩ := rest hsmall
  obtain ⟨inc,inj,lift,sub,test,_⟩ := data
  refine ⟨⟨inc,inj,lift,sub,test,?_⟩,rank,span,?_⟩
  · intro f hf
    rw [test, deriv f]
  · exact third45Rows _ (fun i => LinearMap.range (fieldSigmaRow A
      (sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T))
      (fun j => modelInclusion A B iso (v j)) i)) span unique

end Q484.Curve
