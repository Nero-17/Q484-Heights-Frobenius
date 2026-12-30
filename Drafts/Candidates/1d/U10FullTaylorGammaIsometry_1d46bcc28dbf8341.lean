import Q484.Crystal.LocalReceive23

open Q484.Crystal.NeroFirstCopy Q484.Division NumberField IsDedekindDomain MvPolynomial
open scoped NumberField
set_option maxHeartbeats 1800000
theorem Q484.Crystal.NeroFirstCopy.u10FullTaylorGammaIsometry :
open Q484.Crystal.NeroFirstCopy Q484.Division NumberField IsDedekindDomain MvPolynomial in
open scoped NumberField in
∀ {L C : Type} [Field L] [NumberField L] [NormedField C] [IsUltrametricDist C]
  (F : Type) [Field F] [NumberField F] [Algebra L F]
  (p : ℕ) [hp : Fact p.Prime]
  (τ : L →+* C) (hπ : ‖(p : C)‖ = (p : ℝ)⁻¹),
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  ∃ ρ : ∀ v, fixedUniqueClosure τ →+* receiveField F p (markedPlace τ) v,
    (∀ v, Isometry (ρ v)) ∧
    (∀ v x, ρ v (fixedUniqueClosureMap τ x) =
      algebraMap F (receiveField F p (markedPlace τ) v) (algebraMap L F x)) ∧
    ∀ (I : Type) (Γ : I → fixedUniqueClosure τ) v (q : MvPolynomial I L),
      let embed := (algebraMap F (receiveField F p (markedPlace τ) v)).comp (algebraMap L F)
      eval₂Hom embed (ρ v ∘ Γ) q = ρ v (eval₂Hom (fixedUniqueClosureMap τ) Γ q) ∧
      ‖eval₂Hom embed (ρ v ∘ Γ) q‖ = ‖eval₂Hom τ (fun i => (Γ i).val) q‖ := by
  intro L C _ _ _ _ F _ _ _ p hp τ hπ
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  have hh : ∀ v : ↥(primesOverFinset (markedPlace τ) (𝓞 F)),
      ∃ ρ : fixedUniqueClosure τ →+* receiveField F p (markedPlace τ) v,
        Isometry ρ ∧ ∀ x, ρ (fixedUniqueClosureMap τ x) =
          algebraMap F (receiveField F p (markedPlace τ) v) (algebraMap L F x) := by
    intro v
    exact fixedUniqueExtend (fixedUniqueClosureMap τ)
      ((algebraMap F (receiveField F p (markedPlace τ) v)).comp (algebraMap L F))
      (fixedUniqueClosureMap_dense τ) (fun x => fixedUniqueDVR F p τ hπ v x)
  choose ρ hi hb using hh
  refine ⟨ρ, hi, hb, ?_⟩
  intro I Γ v q embed
  have e : eval₂Hom embed (ρ v ∘ Γ) =
      (ρ v).comp (eval₂Hom (fixedUniqueClosureMap τ) Γ) := by
    apply MvPolynomial.ringHom_ext
    · intro i
      simp [embed, hb]
    · intro i
      simp
  have u : eval₂Hom τ (fun i => (Γ i).val) =
      (fixedUniqueClosure τ).subtype.comp (eval₂Hom (fixedUniqueClosureMap τ) Γ) := by
    apply MvPolynomial.ringHom_ext
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X']
      rfl
  rw [e, u, RingHom.comp_apply, RingHom.comp_apply]
  refine ⟨rfl, ?_⟩
  have hn := (hi v).dist_eq (eval₂Hom (fixedUniqueClosureMap τ) Γ q) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at hn
  exact hn
