import Q484.General.DenseSelection
import Q484.Main.SelectedSequence
import Q484.Stopping.Symmetry
import Q484.Stopping.ActualSampling
import Q484.Smooth.GlobalFull
import Q484.Readout.Functional

open scoped Classical

set_option maxHeartbeats 1600000 in
theorem Q484.OneEquation.u10StopSample :
    ∀ {k d p b dim r j q : ℕ} (e : Fin d) (w : Fin d → ℂ) (P : Finset ℕ),
     Q484.General.DenseSelectedAt (fun _ : Fin k => e) (fun x => ∏ i, w (x i))
       (Q484.Stopping.symmetryForms (Fin d) k) k p b dim r j q P →
     let F := Q484.General.stageSystem (fun x : Fin k → Fin d => ∏ i, w (x i))
       (Q484.Stopping.symmetryForms (Fin d) k) dim (Q484.Scales.level b dim) (Q484.Scales.cutoff b) r j
     let m := Q484.Main.sampledIndex F P q
     let N := m ^ k
     q.Prime ∧ p < q ∧ (∀ l ∈ P, l < q) ∧
     Q484.Main.stageSize dim (Q484.Scales.level b dim r) j ≤ m ∧
     m ≤ 2 * Q484.Main.stageSize dim (Q484.Scales.level b dim r) j ∧
     0 < N ∧ ∃ (hq : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
     ∀ C : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Fin d) → ZMod l.val),
     (∀ l : ↥P, IsCompl (Q484.Stopping.reducedEquationLattice l.val F) (C l)) →
     let S := Q484.Stopping.samplingSubgroup (fun _ : Fin k => e) P hq hd C
     S.index = m ∧ ¬ p ∣ m ∧
     ∀ [NeZero N] [Fintype S] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
       [Algebra K L] (σ : K →+* ℂ) (σ₀ : L →ₐ[ℚ] ℂ),
     (∀ t : K, σ₀ (algebraMap K L t) = σ t) →
     ∀ (v : Fin d → K) (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
     (∀ i j, (∑ z, U i z j * σ (v z)) = w j) →
     let h₀ := fun x => algebraMap K L (Q484.Readout.pureCoordinates k v x)
     let h := Q484.Smooth.globalFullTransform U (fun x => σ₀ (h₀ x))
     h = (fun x => ∏ i, w (x i)) ∧
     ∀ a : ℕ, k ≤ a → Q484.Stopping.sampledBounds h m a N S
    := by
  intro k d p b dim r j q e w P selected F m N
  obtain ⟨prime, large, above, lower, upper, positive, hq, hd, allC⟩ := selected.sampling
  refine ⟨prime, large, above, lower, upper, positive, hq, hd, ?_⟩
  intro C hC S
  obtain ⟨index, coprime, bounds⟩ := allC C hC
  refine ⟨index, coprime, ?_⟩
  intro _ _ K L _ _ _ _ _ σ σ₀ extend v U action h₀ h
  have direction : h = (fun x => ∏ i, w (x i)) := by
    funext x
    change (∑ y : Fin k → Fin d, (∏ i, U i (y i) (x i)) *
      σ₀ (algebraMap K L (∏ i, v (y i)))) = ∏ i, w (x i)
    calc
      _ = ∏ i : Fin k, ∑ z : Fin d, U i z (x i) * σ (v z) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl ?_
        intro y _
        rw [extend, map_prod, Finset.prod_mul_distrib]
      _ = _ := Finset.prod_congr rfl fun i _ => action i (x i)
  refine ⟨direction, ?_⟩
  intro a ha
  rw [direction]
  obtain ⟨T, left, right, forward, inverse⟩ := bounds
  have log_nonneg : 0 ≤ Real.log (m : ℝ) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))
  have cost : Real.exp (((k : ℝ) + 6) * m * Real.log m) ≤
      Real.exp (((a : ℝ) + 6) * m * Real.log m) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [show (k : ℝ) ≤ a by exact_mod_cast ha]) (Nat.cast_nonneg m)) log_nonneg)
  exact ⟨T, left, right, fun x y => (forward x y).trans cost,
    fun x y => (inverse x y).trans cost⟩
