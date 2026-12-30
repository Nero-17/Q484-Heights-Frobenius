import N17FixedBasisShear
import JMapHeightN17Matrix

namespace Q484.Height
open Matrix

/-- TeX 1920–1938 and 2149–2156. The node set may be restricted to any
integral size box. The marked scale and the basis are fixed before the
node and the embedding. The period chart is supplied by the geometric
realization, independently of the node. -/
theorem fusionRec043Node {I J S B Node F L : Type}
    [Field F] [Field L] [Algebra F L]
    [AddCommGroup S] [Module ℂ S] [Fintype B] [DecidableEq B]
    (b : Module.Basis B ℂ (SampleSpace ℂ I J S))
    (row col : J → I) (n₀ : ℕ)
    (l : Node → I → ℂ × ℂ) (χ : Node → I → ℂ) (g : Node → J → ℂ)
    (τ : ℂ) (hτ : τ ≠ 0)
    (Ω : (F →+* ℂ) → Matrix B B ℂ) (hΩ : ∀ σ, IsUnit (Ω σ).det) :
    let K := fun γ => LinearMap.toMatrix b b
      (sampleShear row (n₀ : ℂ) (l γ) (fun j => (l γ (col j)).1)
        (χ γ ∘ col) (g γ)).toLinearMap
    let res := fun ρ : L →+* ℂ => ρ.comp (algebraMap F L)
    let M := fun γ (ρ : L →+* ℂ) => (K γ)⁻¹ * Ω (res ρ)
    let D := fun σ => τ • (Ω σ)⁻¹
    ∀ γ, IsUnit (K γ).det ∧
      ∀ ρ, τ • (M γ ρ)⁻¹ = D (res ρ) * K γ ∧
      ∀ u : SampleSpace ℂ I J S,
        (τ • (M γ ρ)⁻¹) *ᵥ b.repr u = (D (res ρ)) *ᵥ b.repr
          (u.1, fun i => u.2.1 i - ((n₀ : ℂ) * u.1) • l γ i,
            fun j => u.2.2.1 j - χ γ (col j) * (u.2.1 (row j)).1 +
              (l γ (col j)).1 * (u.2.1 (row j)).2 - (n₀ : ℂ) * u.1 * g γ j,
            u.2.2.2) := by
  intro K res M D
  have hk : ∀ γ, IsUnit (K γ).det := fun γ =>
    (n17_fixed_basis_shear b row col (n₀ : ℂ) (l γ) (χ γ) (g γ)).2.2.1
  intro γ
  refine ⟨hk γ, ?_⟩
  intro ρ
  have h := Q484.Native1421.n17_matrix (F := F) (L := L) τ hτ Ω K hk hΩ γ
  refine ⟨h.1 γ ρ, ?_⟩
  intro u
  have shear := (n17_fixed_basis_shear b row col (n₀ : ℂ) (l γ) (χ γ) (g γ)).2.2.2.2 u
  exact (h.2 ρ (b.repr u)).trans (congrArg (fun v => (D (res ρ)) *ᵥ v) shear)

#print axioms fusionRec043Node
end Q484.Height
