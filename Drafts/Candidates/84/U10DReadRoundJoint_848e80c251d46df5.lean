import Q484.ChartPhysical.MixedSourceRound
import Q484.Smooth.SimplexMass
import U10DReadFixedDegree
import U10FullTaylorInitialPrice

open Q484.ChartPhysical Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 3000000
theorem Q484.ChartPhysical.u10DReadRoundJoint :
open Q484.ChartPhysical Q484.Local Q484.Smooth MvPolynomial in
∀ {Vars ι F Λ Y : Type} [Fintype Vars] [Fintype ι] [Field F] [NumberField F] [Algebra F ℂ]
    (i : F) (hi : algebraMap F ℂ i = Complex.I)
    (P Z : Λ → MvPolynomial (Vars ⊕ (ι × Fin 3)) ℂ) (M bits D : ℕ)
    (hd : ∀ w, (P w).totalDegree + M * (Z w).totalDegree ≤ D)
    {B R W : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ w z, (∀ j, ‖z j‖ = 1) → ‖eval z (P w)‖ ≤ B)
    (hZ : ∀ w z, (∀ j, ‖z j‖ = 1) → ‖eval z (Z w)‖ ≤ R)
    (z : Y → (Vars ⊕ (ι × Fin 3)) → ℂ) (f : Λ → Y → ℂ) (K : Λ → ℝ)
    (good : ∀ w y,
      (∀ j, ‖z y j‖ ≤ W) ∧ ‖eval (z y) (P w) - f w y‖ ≤ K w * (1/2:ℝ)^M ∧
      8 * ‖eval (z y) (Z w)‖ ≤ (M : ℝ) ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Vars ⊕ (ι × Fin 3)) * W ^ D) +
        (K w * Real.exp ‖eval (z y) (Z w)‖ + 2 * ‖f w y‖) * (1 / 2 : ℝ) ^ M ≤ (1/2:ℝ)^(M/2)),
    ∃ q : Λ → MvPolynomial (Vars ⊕ (ι × Fin 3)) F, (∀ w, (q w).totalDegree ≤ D ∧
      (∀ e, ∃ l n : ℤ, (2 : F) ^ bits * (q w).coeff e = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ (q w).support, ‖τ ((q w).coeff e)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card (Vars ⊕ (ι × Fin 3)) * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∀ y, ‖eval (z y) (MvPolynomial.map (algebraMap F ℂ) (q w)) -
        f w y * Complex.exp (eval (z y) (Z w))‖ ≤ (1/2:ℝ)^(M/2)) ∧
    (∀ (τ : F →+* ℂ) t, simplexMass (MvPolynomial.map τ (q t)) ≤
      ((D : ℝ) + 1) ^ Fintype.card (Vars ⊕ (ι × Fin 3)) * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
    (∀ {E V : Type} [NormedField E] [CharZero E] [IsUltrametricDist E]
      [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] E] (φ : F →+* E)
      (e : (Vars ⊕ (ι × Fin 3)) → V) (w : V → ℝ) (H : ℝ), 1 ≤ H →
      (∀ a, w (e a) ≤ H) → ∀ t, ChartBound (K := E) (X : V → MvPolynomial V E) w
        (MvPolynomial.map φ (MvPolynomial.rename e (q t))) ((2:ℝ)^bits * H^D)) ∧
    ∀ {L : Type} [Field L] [Algebra F L] (sz b H r H₁ : ℕ) (radius : ℝ),
      (sz : ℝ) ≤ (2:ℝ)^b → 1 ≤ radius → radius ≤ (2:ℝ)^r →
      ((D : ℝ) + 1) ^ Fintype.card (Vars ⊕ (ι × Fin 3)) * (B * Real.exp R + 2 / (2 : ℝ) ^ bits) ≤ (2:ℝ)^H →
      D * Fintype.card (ι × Fin 3) + (D * Fintype.card (Vars ⊕ (ι × Fin 3)) + H + b * D) + r * D ≤ H₁ →
      ∀ (j : Vars → Fin sz) t (φ : L →ₐ[F] ℂ),
        let x := fun a => ((j a).val : ℤ)
        let p := threeGridManySpecializeN6 L x (q t)
        p.totalDegree ≤ D ∧ (∑ a ∈ p.support, ‖φ (p.coeff a)‖) * radius ^ D ≤ (2:ℝ)^H₁ := by
  intro Vars ι F Λ Y _ _ _ _ _ i hi P Z M bits D hd B R W hB hW hP hZ z f K good
  classical
  obtain ⟨q, hq⟩ := mixedSourceRound (algebraMap F ℂ) i hi P Z M bits D hd hB hW hP hZ z f K good
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro τ t
    unfold simplexMass
    rw [support_map_of_injective _ τ.injective]
    simpa only [coeff_map] using (hq t).2.2.1 τ
  · intro E V _ _ _ _ _ φ e w H hH hw t
    have him : i ^ 2 = -1 := by
      apply (algebraMap F ℂ).injective
      rw [map_pow, hi, Complex.I_sq, map_neg, map_one]
    exact Q484.Local.u10FullTaylorInitialPrice 3 φ q (fun _ => bits) bits D i him
      (fun _ => le_rfl) (fun u => (hq u).1) (fun u => (hq u).2.1) e w H hH hw t
  · intro L _ _ sz b H r H₁ radius hsz hr hrad hmass hcost
    refine Q484.ChartPhysical.u10DReadFixedDegree (K := L) q sz b D H r H₁ radius hsz hr hrad
      (fun t => (hq t).1) ?_ hcost
    intro t j hj
    exact (Finset.single_le_sum (f := fun e => ‖algebraMap F ℂ ((q t).coeff e)‖)
      (fun _ _ => norm_nonneg _) hj).trans (((hq t).2.2.1 (algebraMap F ℂ)).trans hmass)
