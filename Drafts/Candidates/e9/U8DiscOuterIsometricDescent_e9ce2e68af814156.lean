import U8DiscJetOuterCoefficientIdentity
namespace Q484.Local
open scoped Classical
open Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 2500000
theorem u8DiscOuterIsometricDescent : (open Q484.Local Q484.PositiveSection MvPolynomial in open scoped Classical in
∀ {F Kv L : Type} [Field F] [NormedField Kv] [NormedField L] [Algebra F Kv]
    {n l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F)
    (P : (Fin l → ℕ) → F) (A J : ℕ) (j : Fin l → ℕ) (_hj : (∑ i, j i) ≤ J)
    (σ : F →+* L) (φ : Kv →+* L) (_iso : Isometry φ)
    (_compat : ∀ a, φ (algebraMap F Kv a) = σ a)
    (z : Fin n → Kv) (v : Fin n → L) (_point : φ ∘ z = v)
    (value : F) (δ : ℝ),
    let keep : Finset (Fin n →₀ ℕ) := (discIndices n A).image (fun a => Finsupp.equivFunOnFinite.symm a)
    let b := fun (u : Fin n →₀ ℕ) => zeroSpecialize
      (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, u i),
        MvPolynomial.C (P k) * (∏ i, discSubstitution h x i ^ k i).coeff
          (discIndex j (fun i => u i)))
    let localCoeff := fun u => eval z (MvPolynomial.map (algebraMap F Kv) (b u))
    let ambientCoeff := fun u => eval v (MvPolynomial.map σ (b u))
    (∀ u, φ (localCoeff u) = ambientCoeff u) ∧
    (∀ u : Fin n →₀ ℕ, ‖localCoeff u‖ * δ ^ (∑ i ∈ u.support, u i) =
      ‖ambientCoeff u‖ * δ ^ (∑ i ∈ u.support, u i)) ∧
    (HasSum (fun u : Fin n →₀ ℕ => localCoeff u * ∏ i ∈ u.support, z i ^ u i)
      (algebraMap F Kv value) ↔
      HasSum (fun a : Fin n → ℕ => ambientCoeff (Finsupp.equivFunOnFinite.symm a) *
        ∏ i, v i ^ a i) (σ value)) ∧
    eval z (MvPolynomial.map (algebraMap F Kv) (zeroSpecialize (discJet h x A J P j))) =
      ∑ u ∈ keep, localCoeff u * ∏ i ∈ u.support, z i ^ u i) := by
  classical
  intro F Kv L _ _ _ _ n l h x P A J j hj σ φ iso compat z v point value δ keep b localCoeff ambientCoeff
  have hc : φ.comp (algebraMap F Kv) = σ := RingHom.ext compat
  have he (u : Fin n →₀ ℕ) : φ (localCoeff u) = ambientCoeff u := by
    unfold localCoeff ambientCoeff
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, eval₂_comp_left, hc, point]
  refine ⟨he, ?_, ?_, ?_⟩
  · intro u
    have hn : ‖φ (localCoeff u)‖ = ‖localCoeff u‖ := by
      simpa only [map_zero, dist_zero_right] using iso.dist_eq (localCoeff u) 0
    rw [← he u, hn]
  · let E : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
    let g := fun a : Fin n → ℕ => ambientCoeff (E.symm a) * ∏ i, v i ^ a i
    let f := fun u : Fin n →₀ ℕ => localCoeff u * ∏ i ∈ u.support, z i ^ u i
    have hfg : φ ∘ f = g ∘ E := by
      funext u
      have hv (i : Fin n) : φ (z i) = v i := congrFun point i
      have hp : (∏ i ∈ u.support, v i ^ u i) = ∏ i, v i ^ u i :=
        Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
      simp only [Function.comp_apply, f, g, map_mul, he, map_prod, map_pow, hv,
        Equiv.symm_apply_apply, hp]
      rfl
    change HasSum f (algebraMap F Kv value) ↔ HasSum g (σ value)
    rw [← E.hasSum_iff (f := g), ← hfg, ← compat value]
    exact (iso.isUniformInducing.isInducing.hasSum_iff (g := φ) f (algebraMap F Kv value)).symm
  · have hex : zeroSpecialize (discJet h x A J P j) =
        ∑ u ∈ keep, b u * monomial u (1 : F) :=
      (u8DiscJetOuterCoefficientIdentity h x P A J j hj).2
    rw [hex]
    simp only [localCoeff, map_sum, map_mul, MvPolynomial.map_monomial, map_one,
      MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
end Q484.Local
