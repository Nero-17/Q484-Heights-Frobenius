import Q484.MixedSlots.ThreeGridExpansion
import Q484.MixedSlots.ThreeGridPlaceErrorN6
import Q484.Local.ReceivingTail

open Q484.ChartPhysical MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
theorem Q484.ChartPhysical.u10FullTaylorGammaDescent :
open Q484.ChartPhysical MvPolynomial in
open scoped Classical in
∀ {K F E Vars ι G L C : Type} [Field K] [Field F] [Algebra K F] [Field E]
  [Fintype Vars] [Fintype ι] [NontriviallyNormedField L] [NormedField C]
  {d : ℕ} (J H : ℕ) (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (Q : ℕ → MvPolynomial (Vars ⊕ ι) K)
  (values : G → ι → F) (π : Equiv.Perm G) (σ : F →+* L)
  (u : K →+* E) (ρ : E →+* L) (Γ : Vars → E)
  (lift : L →+* C) (τ : K →+* C) (incl : E →+* C)
  (bad : Finset G) (scale δ : ℝ) (z : L)
  (A : G → (Fin d → ℕ) → ℕ → L),
  (∀ a, ‖lift a‖ = ‖a‖) →
  (∀ a, lift (σ (algebraMap K F a)) = τ a) →
  (∀ a, lift (ρ a) = incl a) →
  (∀ a, incl (u a) = τ a) →
  (∀ y ∉ bad, ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J →
    ∀ n, ‖lift (A y j n)‖ * δ ^ n ≤ (2 : ℝ)^scale) →
  (∀ y ∉ bad, ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J → ∀ n ≤ H,
    eval₂Hom (eval₂Hom τ (fun i => lift (σ (values (π y) i))))
      (fun i => incl (Γ i)) (threeGridTaylor W (Q n) j) =
        lift (A y j n) * lift z ^ n) →
  (∀ a, ρ (u a) = σ (algebraMap K F a)) ∧
  (∀ y ∉ bad, ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J →
    ∀ n, ‖A y j n‖ * δ ^ n ≤ (2 : ℝ)^scale) ∧
  (∀ y ∉ bad, ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J → ∀ n ≤ H,
    eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (values (π y) i)))
      (fun i => ρ (Γ i)) (threeGridTaylor W (Q n) j) = A y j n * z ^ n) := by
  intro K F E Vars ι G L C _ _ _ _ _ _ _ _ d J H W Q values π σ u ρ Γ lift τ incl bad scale δ z A
  intro hn hb he hu hprice hlayer
  refine ⟨?_, ?_, ?_⟩
  · intro a
    apply lift.injective
    rw [he, hu, hb]
  · intro y hy j hj n
    simpa only [hn] using hprice y hy j hj n
  · intro y hy j hj n hN
    have hc : lift.comp (eval₂Hom (ρ.comp u) (fun i => σ (values (π y) i))) =
        eval₂Hom τ (fun i => lift (σ (values (π y) i))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, eval₂Hom_C, he, hu]
      · intro i
        simp only [RingHom.comp_apply, eval₂Hom_X']
    have hall : lift.comp (eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (values (π y) i)))
        (fun i => ρ (Γ i))) =
        eval₂Hom (eval₂Hom τ (fun i => lift (σ (values (π y) i)))) (fun i => incl (Γ i)) := by
      apply MvPolynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply, eval₂Hom_C]
        exact DFunLike.congr_fun hc q
      · intro i
        simp only [RingHom.comp_apply, eval₂Hom_X', he]
    apply lift.injective
    rw [map_mul, map_pow]
    exact (DFunLike.congr_fun hall (threeGridTaylor W (Q n) j)).trans (hlayer y hy j hj n hN)
