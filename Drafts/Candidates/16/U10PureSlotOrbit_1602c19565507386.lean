import Q484.MixedSlots.Comparison
import Q484.OneEquation.OrbitExclusion

open scoped Classical

theorem Q484.MixedSlots.u10PureSlotOrbit :
    ∀ {ι θ F : Type} [Fintype ι] [DecidableEq ι] [Fintype θ] [DecidableEq θ] [Field F]
    {k d : ℕ} (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F)) (e : Fin d → F)
    (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ)) (w : Fin d → ℂ) (C : ℝ) (s : ℕ)
    (f : MvPolynomial ι F) (c : (Fin (k+1) → Fin d) → ℚ) (b : ℂ) (v₁ v₂ : ι → ℂ),
    let Y := Q484.OneEquation.direction K e σ D
    let Z := Q484.MixedSlots.slotPolynomialSample (k+1) K (Q484.Readout.pureCoordinates (k+1) e) σ D
    (∀ z, ∃ u : θ → ℂ, Y z = (T.map (MvPolynomial.eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^s) →
    (∀ z, Q484.Readout.continuousRationalFunctional ℂ c (Q484.General.polynomialSample (k+1) K e σ D z) = b * MvPolynomial.eval₂Hom σ z f) →
    LinearIndependent ℂ ![Y v₁, Y v₂] →
    (∀ z, Z z = Q484.General.polynomialSample (k+1) K e σ D z) ∧
    (∀ z, ∃ u : θ → ℂ, Y z = (T.map (MvPolynomial.eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧
      Z z = (Q484.General.tensorMatrix (k+1) (T.map (MvPolynomial.eval₂Hom (Rat.castHom ℂ) u))).mulVec
        (Q484.Readout.pureCoordinates (k+1) w) ∧ ‖u‖ ≤ C*(1+‖z‖)^s) ∧
    (∀ z, Q484.Readout.continuousRationalFunctional ℂ c (Z z) = b * MvPolynomial.eval₂Hom σ z f) ∧
    LinearIndependent ℂ ![Z v₁, Z v₂] := by
  intro ι θ F _ _ _ _ _ k d K e σ D T w C s f c b v₁ v₂ Y Z orbit read hi
  have eqSample : ∀ z, Z z = Q484.General.polynomialSample (k+1) K e σ D z := by
    intro z
    have hm : σ ∘ Q484.Readout.pureCoordinates (k+1) e =
        Q484.Readout.pureCoordinates (k+1) (σ ∘ e) := by
      funext j
      simp only [Function.comp_apply, Q484.Readout.pureCoordinates, map_prod]
    dsimp only [Z, Q484.MixedSlots.slotPolynomialSample, Q484.General.polynomialSample]
    rw [hm, Q484.Readout.tensorAction_pure, ← Matrix.mulVec_mulVec]
  refine ⟨eqSample, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨u, hu, hbound⟩ := orbit z
    refine ⟨u, hu, ?_, hbound⟩
    rw [eqSample]
    change (fun x : Fin (k+1) → Fin d => ∏ i, Y z (x i)) =
      (Q484.General.tensorMatrix (k+1) (T.map (MvPolynomial.eval₂Hom (Rat.castHom ℂ) u))).mulVec
        (fun x => ∏ i, w (x i))
    rw [Q484.General.tensorMatrix_pure, hu]
  · intro z
    rw [eqSample]
    exact read z
  · rw [eqSample v₁, eqSample v₂]
    exact Q484.General.tensor_pair k (Y v₁) (Y v₂) hi
