import Q484.Smooth.GlobalPassive
import Q484.Spectral.ReindexGauge
namespace Q484.Smooth
open scoped Kronecker
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

theorem earlyN5PassiveFrame120
    {A L Q Λ X F W I P Y T : Type} {H : ℕ}
    [DecidableEq Q] [DecidableEq P] [DecidableEq A] [DecidableEq Λ] [DecidableEq Y]
    [Fintype A] [Fintype L] [Fintype Q] [Fintype W] [Fintype I]
    (lab : Λ ≃ L × Q) (orb : A × L ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : I × ((Q × W) × P) ≃ Fin H)
    (fr₀ : W × I ≃ F) (fr : T → W × I ≃ F)
    (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (K : T → Matrix (((A × L) × (Q × W)) × I) (((A × L) × (Q × W)) × I) ℂ) :
    let c₀ := globalPassiveCol lab fr₀ A
    let C := (globalBlocksC Λ ((1 : Matrix A A ℂ) ⊗ₖ M)).submatrix id c₀
    let R := (globalBlocksD Λ ((1 : Matrix A A ℂ) ⊗ₖ D)).submatrix c₀ id
    let E₀ := globalPassiveRow lab orb row
    let E₁ := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    ∀ t, let π := c₀.trans (globalPassiveCol lab (fr t) A).symm
      passiveTransport E₀ E₁ (globalPassiveCore (fr t) row idx M) * K t *
        passiveTransport E₁ E₀ (globalPassiveCore (fr t) row idx D.transpose).transpose =
      C * (K t).submatrix π π * R := by
  intro c₀ C R E₀ E₁ t π
  let Ct := passiveTransport E₀ E₁ (globalPassiveCore (fr t) row idx M)
  let Rt := passiveTransport E₁ E₀ (globalPassiveCore (fr t) row idx D.transpose).transpose
  have hc : Ct.submatrix id π = C := by
    unfold Ct E₀ E₁
    rw [← globalPassiveTransport lab orb (fr t) row idx M]
    ext i j : 1
    simp only [C, Matrix.submatrix_apply, π, Equiv.trans_apply, Equiv.apply_symm_apply, id_eq]
  have hr : Rt.submatrix π id = R := by
    unfold Rt E₀ E₁
    rw [← globalPassiveTransportD lab orb (fr t) row idx D]
    ext i j : 1
    simp only [R, Matrix.submatrix_apply, π, Equiv.trans_apply, Equiv.apply_symm_apply, id_eq]
  calc
    _ = (Ct * K t * Rt).submatrix id id := rfl
    _ = _ := by
      rw [Q484.Spectral.gaugeSubmatrixMul id π id,
        Q484.Spectral.gaugeSubmatrixMul id π π, hc, hr]
end Q484.Smooth
