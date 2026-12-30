import Q484.Criterion.SpecializeEval
import Q484.Local.DiscExpansion
namespace Q484.Local
open scoped Classical
open Q484.PositiveSection MvPolynomial
theorem n9DiscSpecializedExpansion : open Q484.Local Q484.PositiveSection MvPolynomial in
open scoped Classical in
∀ {F L W : Type} [Field F] [NormedField L] {n l : ℕ}
    (σ : F →+* L) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (x : F) (v : Fin n → L) (P : W → (Fin l → ℕ) → F),
    let b := fun w (j : Fin l → ℕ) (u : Fin n →₀ ℕ) => zeroSpecialize
      (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, u i),
        MvPolynomial.C (P w k) * (∏ i, discSubstitution h x i ^ k i).coeff
          (discIndex j (fun i => u i)))
    ∀ w j u, eval v (MvPolynomial.map σ (b w j u)) =
      discExpansion h (σ x) v (σ ∘ P w) j (fun i => u i) := by
  intro F L W _ _ n l σ h x v P b w j u
  dsimp only [b]
  rw [Q484.Criterion.zeroSpecialize_map_eval]
  unfold discExpansion
  simp only [map_sum, map_mul, MvPolynomial.map_C, eval_C, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map]
  simp only [map_prod, map_pow, discSubstitution_map, discSubstitution_eval]
  rfl
end Q484.Local
