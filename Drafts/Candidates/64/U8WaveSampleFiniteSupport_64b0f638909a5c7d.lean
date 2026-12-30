import Q484.Local.WaveTaylor
import Q484.Tensor.UniformWave
namespace Q484.Local
open scoped Classical
open Q484.Arch Q484.Tensor MvPolynomial

set_option maxHeartbeats 3000000 in
theorem u8WaveSampleFiniteSupport : (open scoped Classical in
open Q484.Arch Q484.Local Q484.Tensor MvPolynomial in
∀ {F V X I R D A : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq A]
    {m₀ s₀ d : ℕ} (y : ℝ)
    (K : V → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (jets : Finset (Fin d → ℕ)) (idx : I ≃ A × ↥jets)
    (e : I ≃ R × D) (π : V → Equiv.Perm I)
    (C : Matrix (R × D) (R × D) F)
    (b : (Fin (m₀*s₀) × Bool) → ℤ → A → (Fin d → ℕ) → (X →₀ ℕ) → MvPolynomial X F)
    (keep : Finset (X →₀ ℕ)) (x : ∀ v, X → K v) (hx : ∀ v i, ‖x v i‖ ≤ 1),
    let raw := fun w : waveDomain m₀ s₀ y =>
      (polyGridJet jets (fun i k => ∑ a ∈ keep, b w.1.1 w.1.2 i k a * monomial a (1 : F))).submatrix idx idx
    let coeffMatrix := fun z : waveDomain m₀ s₀ y × (X →₀ ℕ) =>
      ((raw z.1).map (fun p => p.coeff z.2)).submatrix e.symm e.symm
    let support := fun w : waveDomain m₀ s₀ y =>
      (Finset.univ.biUnion fun i : I => Finset.univ.biUnion fun j : I =>
        (raw w i j).support).image (fun a => (w,a))
    let weight := fun v (z : waveDomain m₀ s₀ y × (X →₀ ℕ)) =>
      ∏ i ∈ z.2.support, x v i ^ z.2 i
    let sample := fun v w => (waveShear (π v) (raw w)).map (MvPolynomial.map (algebraMap F (K v)))
    let row := fun z => (coeffMatrix z).submatrix e e
    let correction := fun v => (waveShear (π v) (C.submatrix e e)).map (algebraMap F (K v))
    ∀ w, (∀ z ∈ support w, z.1 = w) ∧
      (∀ v z, ‖weight v z‖ ≤ 1) ∧
      (∀ v, (sample v w).map (eval (x v)) =
        ∑ z ∈ support w, weight v z • (waveShear (π v) (row z)).map (algebraMap F (K v))) ∧
      ∀ v, (sample v w).map (eval (x v)) * correction v =
        ∑ z ∈ support w, weight v z •
          ((waveShear (π v) (row z)).map (algebraMap F (K v)) * correction v)) := by
  classical
  intro F V X I R D A field fi di da m₀ s₀ d y K norms alg jets idx e π C b keep x hx
    raw coeffMatrix support weight sample row correction w
  have expand : ∀ v, (sample v w).map (eval (x v)) =
      ∑ z ∈ support w, weight v z • (waveShear (π v) (row z)).map (algebraMap F (K v)) := by
    intro v
    ext i j
    dsimp only [support]
    rw [Finset.sum_image (by
      intro a _ b _ h
      exact congrArg Prod.snd h)]
    simp only [sample, Matrix.map_apply, waveShear, Matrix.submatrix_apply,
      MvPolynomial.eval_map, MvPolynomial.eval₂_eq, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, row, coeffMatrix, Equiv.symm_apply_apply, weight]
    let allTerms := Finset.univ.biUnion fun i : I => Finset.univ.biUnion fun j : I =>
      (raw w i j).support
    have sub : (raw w (π v i) (π v j)).support ⊆ allTerms := by
      intro u hu
      exact Finset.mem_biUnion.mpr ⟨π v i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨π v j, Finset.mem_univ _, hu⟩⟩
    rw [Finset.sum_subset sub (by
      intro u _ hu
      rw [MvPolynomial.notMem_support_iff.mp hu, map_zero, zero_mul])]
    apply Finset.sum_congr rfl
    intro u _
    exact mul_comm _ _
  refine ⟨?_, ?_, expand, ?_⟩
  · intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    rfl
  · intro v z
    dsimp only [weight]
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx v i)
  · intro v
    rw [expand v, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun z _ => Matrix.smul_mul _ _ _

end Q484.Local
