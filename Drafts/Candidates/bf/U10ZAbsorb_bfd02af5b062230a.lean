import Q484.MixedFull.RestoreBox
import Q484.Arch.JetOperator
import Q484.Smooth.GlobalBoxesCard
import Q484.MixedFull.DivisionRank

namespace Q484.Mixed
open Q484.Smooth Q484.Arch
open scoped Classical

theorem u10ZAbsorb :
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
      Real.log (max 1 ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖) ≤ 8*T*Real.log 2 := by
  intro price d J N _ X I inv basis A err B Z U V H ε W T hu hv hh he hw cut hi hb ha herr hB hT hd hU hV hH hε hW
  have eq : Fintype.card X = Fintype.card I := by
    unfold X I
    rw [Fintype.card_prod, Fintype.card_prod]
    exact congrArg (fun n => Fintype.card (JetIndex d J) * n)
      (Fintype.card_congr (frequencyEquiv
        (fun x : Multiplicative (Fin d → ZMod N) => x.toAdd)
        ⟨fun _ _ h => congrArg Multiplicative.ofAdd h, fun y => ⟨Multiplicative.ofAdd y, rfl⟩⟩))
  have dim : Fintype.card I ≤ (J * N)^d := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_pow]
    exact Nat.mul_le_mul_right _ (jetIndex_card_le_pow d J)
  let t : ℝ := (2:ℝ)^T
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (by linarith)
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hI : (Fintype.card I : ℝ) ≤ t := (Nat.cast_le.mpr dim).trans hd
  have hX : (Fintype.card X : ℝ) ≤ t := by rw [eq]; exact hI
  have hprice := price inv basis A err B Z U V H ε W hu hv hh he hw cut hi hb ha herr hB
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤ (2:ℝ)^(6*T+2) := by
    refine hprice.trans ?_
    calc
      _ ≤ t * (t^2 * t * (t+t) * t + t) := by
        change U ≤ t at hU
        change V ≤ t at hV
        change H ≤ t at hH
        change ε ≤ t at hε
        change W ≤ t at hW
        gcongr
      _ = 2*t^6 + t^2 := by ring
      _ ≤ 4*t^6 := by
        have hsq := pow_le_pow_right₀ ht (show 2 ≤ (6:ℕ) by decide)
        linarith [show 0 ≤ t^6 by positivity]
      _ = (2:ℝ)^(6*T+2) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_comm (6:ℝ) T,
          Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        unfold t
        norm_num
        <;> ring
  refine ⟨eq, dim, hnorm, ?_⟩
  have hmax := max_le (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
    (show 0 ≤ 6*T+2 by linarith)) hnorm
  refine (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax).trans ?_
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

end Q484.Mixed
