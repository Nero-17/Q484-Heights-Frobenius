import EarlyN2Select25
import Q484.Main.CharacterIntroduction25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Refs25 CategoryTheory.Limits
open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Arch
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem earlyN2Cutoff25 (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (A : AbelianVariety ℚ) [Module.Finite ℤ A.points] (simple : d11ClosedSimple A)
    (milne : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      MilneSections25 P) (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (D : A.parameters (Fin n)) (log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p])),
      A.goodParameters D ∧ A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
      ∀ Γ : AddSubgroup A.points,
        let k := min (Module.finrank ℚ (lieSpace A.variety A.origin)) (Module.finrank ℤ Γ)
        ∃ (c : Fin k → Γ) (row : Fin k → Fin n),
          (Matrix.of (fun i j => log (A.extend ℚ_[p] (c j).val) (row i))).det ≠ 0 := by
  have hr := (characterIntroduction25 r distance cutoff ball extension comparison boundary plane).2.2.2
  obtain ⟨n,D,hD,_,_,log,_,_,_,_,_,hn,_,_,hall⟩ := hr A simple milne p
  refine ⟨n,D,log,hD,hn,?_⟩
  intro Γ k
  obtain ⟨S,hS,hdim,_⟩ := hall Γ
  let v := fun x : Γ => log (A.extend ℚ_[p] x.val)
  obtain ⟨ι,b,_,hs,hi⟩ := exists_linearIndependent' ℚ_[p] v
  letI : Finite ι := hi.finite
  letI : Fintype ι := Fintype.ofFinite ι
  let M : Matrix (Fin n) ι ℚ_[p] := Matrix.of (fun i j => v (b j) i)
  have he : M.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range (v ∘ b))) = k
    rw [hs]
    exact (congrArg (fun U => Module.finrank ℚ_[p] U) hS.symm).trans hdim
  have hk : min (Fintype.card (Fin n)) k = k :=
    min_eq_right (he ▸ M.rank_le_card_height)
  have h := earlyN2Select25 M k (by rw [hk,he])
  rw [hk] at h
  obtain ⟨c,row,_,hd⟩ := h
  exact ⟨b ∘ c,row,hd⟩

end Q484.Main
