import Q484.MixedSlots.ThreeGridExpansion
import Q484.Local.GeneratedRadius
import Q484.Local.TowerDerivative

open Q484.ChartPhysical Q484.PositiveSection Q484.Readout Q484.Local MvPolynomial
open scoped Classical
set_option maxHeartbeats 3600000
theorem Q484.ChartPhysical.u10FullTaylorUniformDirection :
(open Q484.ChartPhysical Q484.PositiveSection Q484.Readout Q484.Local MvPolynomial in
open scoped Classical in
∀ {K L Vars ι : Type} [Field K] [NormedField L] [CharZero L]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
  [Fintype Vars] [Fintype ι] {m d : ℕ}
  (φ : K →+* L)
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
  (w : Vars ⊕ ι → ℝ), (∀ i, 0 < w i) →
  (∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
  let T : MvPolynomial (Vars ⊕ ι) K →+* MvPolynomial (Vars ⊕ ι) L := MvPolynomial.map φ
  let D := zeroWordD (threeGridField B)
  let E := zeroWordD (threeGridField W)
  ∃ M N : ℝ, 1 ≤ M ∧ 1 ≤ N ∧
    ∀ (q : MvPolynomial (Vars ⊕ ι) K) (s X₀ R δ : ℝ),
    ChartBound (K := L) X w (T q) s →
    ChartBound (K := L) X w (T x) X₀ →
    0 ≤ R → 0 ≤ δ → (p : ℝ) * X₀ * M * R * δ ≤ 1 →
    ∀ (dir : Vars → L), (∀ i, ‖dir (slot i)‖ ≤ R) →
    ∀ (ev : MvPolynomial (Vars ⊕ ι) L →ₐ[L] L), (∀ i, ‖ev (X i)‖ ≤ w i) →
    ∀ (j : Fin d → ℕ) (n : ℕ),
      ‖∑ a : Fin n → Fin m,
          ev (T (nodeDerivativePolynomial E
            (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) j)) *
          ∏ k : Fin n, dir (slot (a k))‖ * δ ^ n ≤
        s * (N * (p : ℝ)) ^ (∑ i, j i)) →
open Q484.ChartPhysical Q484.PositiveSection Q484.Readout Q484.Local MvPolynomial in
open scoped Classical in
∀ {K L Vars ι : Type} [Field K] [NormedField L] [CharZero L]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
  [Fintype Vars] [Fintype ι] {m d : ℕ}
  (φ : K →+* L)
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
  (w : Vars ⊕ ι → ℝ), (∀ i, 0 < w i) →
  (∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
  let T : MvPolynomial (Vars ⊕ ι) K →+* MvPolynomial (Vars ⊕ ι) L := MvPolynomial.map φ
  let D := zeroWordD (threeGridField B)
  ∃ M N X₀ : ℝ, 1 ≤ M ∧ 1 ≤ N ∧ 0 ≤ X₀ ∧
    ChartBound (K := L) X w (T x) X₀ ∧
    ∀ δ : ℝ, 0 < δ → (p : ℝ) * X₀ * M * δ ≤ 1 →
    ∀ {U : Type} [NormedField U] (lift : U →+* L) (ψ : K →+* U),
    (∀ a, ‖lift a‖ = ‖a‖) → (∀ c, lift (ψ c) = φ c) →
    ∀ (mark dir : Vars → U) (coord : ι → U),
    (∀ i, ‖dir (slot i)‖ ≤ 1) →
    (∀ i, ‖Sum.elim mark coord i‖ ≤ w i) →
    ∀ (q : MvPolynomial (Vars ⊕ ι) K) (s : ℝ), ChartBound (K := L) X w (T q) s →
    ∀ (j : Fin d → ℕ) (n : ℕ),
      ‖∑ a : Fin n → Fin m,
          eval₂Hom (eval₂Hom ψ coord) mark
            (threeGridTaylor W
              (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) j) *
          ∏ k : Fin n, dir (slot (a k))‖ * δ ^ n ≤
        s * (N * (p : ℝ)) ^ (∑ i, j i) := by
  intro h K L Vars ι _ _ _ p _ _ _ _ m d φ B W x slot w hw ultra T D
  obtain ⟨M,N,hM,hN,hbound⟩ := h p φ B W x slot w hw ultra
  obtain ⟨X₀,hx⟩ := generatedChartBound
    (X : Vars ⊕ ι → MvPolynomial (Vars ⊕ ι) L) w (T x)
  rw [aeval_X_left] at hx
  have hx' : ChartBound (K := L) X w (T x) X₀ := hx
  refine ⟨M,N,X₀,hM,hN,chartBound_nonneg (fun i => (hw i).le) hx',hx',?_⟩
  intro δ hδ hrad U _ lift ψ hiso hφ mark dir coord hd he q s hq j n
  let point : Vars ⊕ ι → L := fun i => lift (Sum.elim mark coord i)
  have hev (i) : ‖MvPolynomial.aeval point (X i : MvPolynomial (Vars ⊕ ι) L)‖ ≤ w i := by
    rw [aeval_X]
    unfold point
    rw [hiso]
    exact he i
  have pack (f : MvPolynomial (Vars ⊕ ι) K) :
      lift (eval₂Hom (eval₂Hom ψ coord) mark (threeGridPack f)) =
        MvPolynomial.aeval point (MvPolynomial.map φ f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [threeGridPack, hφ]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      simp only [map_mul, hf, map_X, aeval_X]
      cases i <;> simp [threeGridPack, point]
  have hb := hbound q s X₀ 1 δ hq hx' zero_le_one hδ.le
    (by simpa only [mul_one] using hrad) (fun i => lift (dir i))
    (fun i => by rw [hiso]; exact hd i) (MvPolynomial.aeval point) hev j n
  rw [← hiso (∑ a : Fin n → Fin m,
          eval₂Hom (eval₂Hom ψ coord) mark
            (threeGridTaylor W
              (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) j) *
          ∏ k : Fin n, dir (slot (a k)))]
  rw [map_sum]
  simp only [map_mul, map_prod, threeGridTaylor, pack]
  exact hb
