import Q484.MixedFull.RestoreBox
import Q484.Arch.JetOperator
import Q484.Smooth.GlobalBoxesCard
import Q484.MixedFull.DivisionRank
import Q484.Smooth.SimplexInterpolationNorm
import Q484.MovingCompare.Spaces
import Q484.Scales.PaperDefs

namespace Q484.Mixed
open Q484.Smooth Q484.Arch
open scoped Classical
set_option maxHeartbeats 1800000

theorem u10ZScalePrice :
  ((∀ {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
    (B Z : Matrix I I ℂ) (U V H ε W : ℝ),
    0 ≤ U → 0 ≤ V → 0 ≤ H → 0 ≤ ε → 0 ≤ W →
    inv * (A - err) * basis = B + Z →
    (∀ i x, ‖inv i x‖ ≤ U) →
    (∀ x j, ‖basis x j‖ ≤ V) →
    (∀ x y, ‖A x y‖ ≤ H) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
      (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (H + ε) * V + W)) →
∀ (d J N : ℕ) [NeZero N],
    let X := JetIndex d J × Multiplicative (Fin d → ZMod N)
    let I := JetIndex d J × (Fin d → Fin N)
    ∀ (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
      (B Z : Matrix I I ℂ) (U V H ε W T : ℝ),
      0 ≤ U → 0 ≤ V → 0 ≤ H → 0 ≤ ε → 0 ≤ W →
      inv * (A - err) * basis = B + Z →
      (∀ i x, ‖inv i x‖ ≤ U) →
      (∀ x j, ‖basis x j‖ ≤ V) →
      (∀ x y, ‖A x y‖ ≤ H) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
      1 ≤ T → (((J * N)^d : ℕ) : ℝ) ≤ (2:ℝ)^T →
      U ≤ (2:ℝ)^T → V ≤ (2:ℝ)^T → H ≤ (2:ℝ)^T →
      ε ≤ (2:ℝ)^T → W ≤ (2:ℝ)^T →
      Fintype.card X = Fintype.card I ∧
      Fintype.card I ≤ (J * N)^d ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤ (2:ℝ)^(6*T+2) ∧
      Real.log (max 1 ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖) ≤ 8*T*Real.log 2) →
(∀ {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
    (B Z : Matrix I I ℂ) (U V H ε W : ℝ),
    0 ≤ U → 0 ≤ V → 0 ≤ H → 0 ≤ ε → 0 ≤ W →
    inv * (A - err) * basis = B + Z →
    (∀ i x, ‖inv i x‖ ≤ U) →
    (∀ x j, ‖basis x j‖ ≤ V) →
    (∀ x y, ‖A x y‖ ≤ H) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
      (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (H + ε) * V + W)) →
∀ (m k d power : ℕ) [NeZero (m ^ k)] (D E C z : ℝ) (target : Option ℝ),
  1 ≤ m → 1 ≤ D → 1 ≤ Q484.Scales.smoothR m →
  let R := Q484.Scales.smoothR m
  let N := m ^ k
  let J := Q484.Scales.jetOrder m
  let P := (m:ℝ) * D ^ (2 * Q484.MovingCompare.exponent d k)
  let T := P * R ^ (max 45 (max C (z - 1)))
  let cap := (2:ℝ) ^ ((m:ℝ) * R ^ 45)
  let B₀ := (m:ℝ)^power
  let H₀ := Real.log (1 + (d : ℝ) * (B₀ * ((N : ℝ) + (N : ℝ) * J)))
  let U := Q484.Smooth.simplexLoss d J B₀
  let V := Real.exp ((J:ℝ) * H₀)
  let X := JetIndex d J × Multiplicative (Fin d → ZMod N)
  let I := JetIndex d J × (Fin d → Fin N)
  (((J*N)^d : ℕ) : ℝ) ≤ cap ∧ U ≤ cap ∧ V ≤ cap →
  ∀ (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
    (B Z : Matrix I I ℂ),
    inv * (A - err) * basis = B + Z →
    (∀ i x, ‖inv i x‖ ≤ U) →
    (∀ x j, ‖basis x j‖ ≤ V) →
    (∀ x y, ‖A x y‖ ≤ (2:ℝ)^(P*R^(z-1))) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (2:ℝ)^(P*R^C) →
    1 ≤ T ∧ (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤ 1 ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤ (2:ℝ)^(6*T+2) ∧
    Real.log (max 1 ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖) ≤ 8*T*Real.log 2 := by
  intro absorb price m k d power _ D E C z target hm hD hR
  intro R N J P T cap B₀ H₀ U V X I costs inv basis A err B Z cut hi hb ha herr hB
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hR₁ : 1 ≤ R := hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hD (by unfold Q484.MovingCompare.exponent; positivity))
  have hp₁ : 1 ≤ P := hm₁.trans hp
  have hp₀ : 0 ≤ P := zero_le_one.trans hp₁
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hp₁
    (Real.one_le_rpow hR₁ (le_trans (by norm_num : (0:ℝ) ≤ 45) (le_max_left _ _)))
  have htwo : (1:ℝ) ≤ 2 := by norm_num
  have hcap : cap ≤ (2:ℝ)^T := by
    apply Real.rpow_le_rpow_of_exponent_le htwo
    refine mul_le_mul hp ?_ (by positivity) hp₀
    have h45 := Real.rpow_le_rpow_of_exponent_le hR₁
      (le_max_left (45:ℝ) (max C (z-1)))
    norm_num at h45
    exact h45
  have hprice : ∀ s : ℝ, s ≤ max C (z - 1) → (2:ℝ)^(P*R^s) ≤ (2:ℝ)^T := by
    intro s hs
    exact Real.rpow_le_rpow_of_exponent_le htwo
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁
        (hs.trans (le_max_right _ _))) hp₀)
  have he : (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos htwo
    exact neg_nonpos.mpr (mul_nonneg hp₀ (Real.rpow_nonneg hR₀.le _))
  have hu : 0 ≤ U := by
    unfold U Q484.Smooth.simplexLoss B₀
    positivity
  have hv : 0 ≤ V := (Real.exp_pos _).le
  have hbound := absorb price d J N inv basis A err B Z U V
    ((2:ℝ)^(P*R^(z-1))) ((2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4)))))
    ((2:ℝ)^(P*R^C)) T hu hv (by positivity) (by positivity) (by positivity)
    cut hi hb ha herr hB hT (costs.1.trans hcap) (costs.2.1.trans hcap)
    (costs.2.2.trans hcap) (hprice _ (le_max_right _ _))
    (he.trans (Real.one_le_rpow htwo (zero_le_one.trans hT))) (hprice _ (le_max_left _ _))
  exact ⟨hT, he, hbound.2.2⟩

end Q484.Mixed
