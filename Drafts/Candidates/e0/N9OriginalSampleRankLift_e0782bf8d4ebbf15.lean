import Q484.MixedFull.LiftBound
import Q484.Local.WholeBudget
import Q484.Local.Replacement
namespace Q484.Local
open Q484.Smooth IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 5000000
theorem n9OriginalSampleRankLift : open Q484.Local Q484.Smooth IsDedekindDomain in
open scoped NumberField Classical in
∀ {F I S : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Nonempty I] (p : ℕ) [hp : Fact p.Prime] (K : S → Type)
    [∀ s, NormedField (K s)] [∀ s, IsUltrametricDist (K s)]
    [∀ s, Algebra F (K s)] [∀ s, NormedAlgebra ℚ_[p] (K s)]
    (prime : S → HeightOneSpectrum (𝓞 F))
    (compat : ∀ s a, ‖algebraMap F (K s) a‖ ≤ 1 → (prime s).valuation F a ≤ 1)
    (dense : ∀ s, DenseRange (algebraMap F (K s))) (fw : complexBallApproximation F)
    (H P : ℝ) (hH : 0 ≤ H) (π : S → Equiv.Perm I)
    (A V U : Matrix I I F) (original sample cut old : ∀ s, Matrix I I (K s))
    (unused : S → ℕ) (n c : ℕ)
    (hu : ∀ s, (A.map (algebraMap F (K s)) - original s).rank ≤ unused s)
    (hV : (1 - V).rank * n ≤ 2 * c * Fintype.card I)
    (hU : (1 - U).rank * n ≤ 2 * c * Fintype.card I),
    let new := fun s => (waveShear (π s) U).map (algebraMap F (K s))
    let Z := fun s => (A * V).map (algebraMap F (K s))
    let E := fun s => Z s - original s + sample s * (1 - new s)
    ∀ (heq : ∀ s, sample s * new s = cut s * old s)
      (ht : ∀ s i j, ‖(original s - sample s) i j‖ ≤ (2:ℝ)^(-40 * P))
      (hE : ∀ s i j, ‖E s i j‖ ≤ (2:ℝ)^H),
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let m := 2 * e + ⌈40 * P / L⌉₊ + 1
    let B := (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2
    ∃ lift : S → Matrix I I F,
      (∀ s i j, IsIntegral ℤ ((p:F)^(2*e) * lift s i j)) ∧
      ∀ s,
        let Y := (lift s).map (algebraMap F (K s))
        Y.rank ≤ (E s).rank ∧
        (∀ i j, ‖(E s - Y) i j‖ ≤ (2:ℝ)^(-40 * P)) ∧
        (∀ i j (τ : F →+* ℂ), ‖τ (lift s i j)‖ ≤ ((E s).rank : ℝ) * B) ∧
        Y.rank * n ≤ unused s * n + 4 * c * Fintype.card I ∧
        (∀ i j (τ : F →+* ℂ), ‖τ (lift s i j)‖ * n ≤
          ((unused s : ℝ) * n + 4 * c * Fintype.card I) * B) ∧
        ∀ i j, ‖(Z s - (cut s * old s + Y)) i j‖ ≤ (2:ℝ)^(-40 * P) := by
  classical
  intro F I S _ _ _ _ _ p hp K _ _ _ _ prime compat dense fw H P hH π
  intro A V U original sample cut old unused n c hu hV hU new Z E heq ht hE L e m B
  have fact (s : S) : ∃ (c : Fin (E s).rank → I) (B : Matrix (Fin (E s).rank) I (K s)),
      E s = (E s).submatrix id c * B ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
    obtain ⟨r,c,hd⟩ := exists_rank_minor (E s)
    exact maximumMinorFactorization (E s) (by simp) r c hd
  choose cols coeff hb using fact
  have ultra (s : S) (x y : K s) := IsUltrametricDist.norm_add_le_max x y
  obtain ⟨lift,denom,arch,err⟩ := normalized_joint_lift (K := F)
    (fun s => Fin (E s).rank) K ultra p H P (ballThreshold F)
    (fun s => ballWeight p (prime s)) (fun s => ballWeight_le_one p (prime s))
    prime compat E (fun s => (E s).submatrix id (cols s)) coeff (fun s => (hb s).1)
    (fun s => by simp) (fun s i j => hE s i (cols s j))
    (fun s i j => ((hb s).2 i j).trans (Real.one_le_rpow (by norm_num) hH))
    (ballPlaces K p m prime compat dense ultra fw.real.finite)
  refine ⟨lift,denom,?_⟩
  intro s Y
  have ha (i j : I) (τ : F →+* ℂ) : ‖τ (lift s i j)‖ ≤ ((E s).rank : ℝ) * B := by
    simpa only [Fintype.card_fin] using arch s i j τ
  obtain ⟨hr,hw⟩ := wholeBudget (algebraMap F (K s)) (π s) A V U (lift s)
    (original s) (sample s) (unused s) n c (hu s) hV hU B (sq_nonneg _) (err s).1 ha
  refine ⟨(err s).1,(err s).2,ha,hr,hw,?_⟩
  intro i j
  rw [← heq s,replacement_error_identity (Z s) (original s) (sample s) (new s) Y,Matrix.add_apply]
  exact (ultra s _ _).trans (max_le (ht s i j) ((err s).2 i j))
end Q484.Local
