import Q484.Crystal.LocalReceive23
import Q484.Katz.Entry77MarkedLift

open Q484.Crystal.NeroFirstCopy Q484.Division NumberField IsDedekindDomain MvPolynomial
open scoped NumberField
set_option maxHeartbeats 1800000
theorem Q484.Crystal.NeroFirstCopy.u10FullTaylorGammaLift :
open Q484.Crystal.NeroFirstCopy Q484.Division NumberField IsDedekindDomain MvPolynomial in
open scoped NumberField in
∀ {L C : Type} [Field L] [NumberField L] [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] [CompleteSpace C]
  (F : Type) [Field F] [NumberField F] [Algebra L F]
  (p : ℕ) [hp : Fact p.Prime]
  (τ : L →+* C) (hπ : ‖(p : C)‖ = (p : ℝ)⁻¹),
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  ∀ (ρ : ∀ v, fixedUniqueClosure τ →+* receiveField F p (markedPlace τ) v),
    (∀ v, Isometry (ρ v)) →
    (∀ v x, ρ v (fixedUniqueClosureMap τ x) =
      algebraMap F (receiveField F p (markedPlace τ) v) (algebraMap L F x)) →
    ∃ lift : ∀ v, receiveField F p (markedPlace τ) v →+* C,
      (∀ v a, ‖lift v a‖ = ‖a‖) ∧
      (∀ v x, lift v (algebraMap F _ (algebraMap L F x)) = τ x) ∧
      (∀ v z, lift v (ρ v z) = z.val) ∧
      ∀ (I U : Type) (Γ : I → fixedUniqueClosure τ) v (values : U → F)
        (P : MvPolynomial I (MvPolynomial U L)),
        let embed := algebraMap F (receiveField F p (markedPlace τ) v)
        lift v (eval₂Hom embed (ρ v ∘ Γ) (MvPolynomial.map (eval₂Hom (algebraMap L F) values) P)) =
          eval₂Hom (eval₂Hom τ (fun i => lift v (embed (values i)))) (fun i => (Γ i).val) P := by
  intro L C _ _ _ _ _ _ F _ _ _ p hp τ hπ
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  dsimp only
  intro ρ hi hb
  obtain ⟨lift, hn, hl⟩ := Q484.Katz.entry77MarkedLift F p τ hπ
  have he : ∀ v z, lift v (ρ v z) = z.val := by
    intro v z
    have his : Isometry (lift v) := Isometry.of_dist_eq fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hn]
    refine DenseRange.induction_on (fixedUniqueClosureMap_dense τ) z
      (isClosed_eq (his.continuous.comp (hi v).continuous) continuous_subtype_val) ?_
    intro x
    change lift v (ρ v (fixedUniqueClosureMap τ x)) = τ x
    rw [hb, hl]
  refine ⟨lift, hn, hl, he, ?_⟩
  intro I U Γ v values P
  let emb := algebraMap F (receiveField F p (markedPlace τ) v)
  have hc : ((lift v).comp emb).comp (eval₂Hom (algebraMap L F) values) =
      eval₂Hom τ (fun i => lift v (emb (values i))) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, eval₂Hom_C]
      exact hl v x
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X']
  have hall : ((lift v).comp (eval₂Hom emb (ρ v ∘ Γ))).comp
      (MvPolynomial.map (eval₂Hom (algebraMap L F) values)) =
      eval₂Hom (eval₂Hom τ (fun i => lift v (emb (values i)))) (fun i => (Γ i).val) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, MvPolynomial.map_C, eval₂Hom_C]
      exact DFunLike.congr_fun hc q
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, eval₂Hom_X', Function.comp_apply, he]
  exact DFunLike.congr_fun hall P
