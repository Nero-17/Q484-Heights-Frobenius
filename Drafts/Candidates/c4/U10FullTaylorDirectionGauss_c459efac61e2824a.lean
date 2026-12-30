import Q484.MixedSlots.ThreeGridExpansion
import Q484.Local.GeneratedRadius
import Q484.Local.TowerDerivative

open Q484.ChartPhysical Q484.PositiveSection Q484.Readout Q484.Local MvPolynomial
open scoped Classical
set_option maxHeartbeats 3600000
theorem Q484.ChartPhysical.u10FullTaylorDirectionGauss :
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
        s * (N * (p : ℝ)) ^ (∑ i, j i) := by
  intro K L Vars ι _ _ _ p _ _ _ _ m d φ B W x slot w hw ultra T D E
  classical
  have words {r : ℕ} (V : Fin r → ι → MvPolynomial (Vars ⊕ ι) K) :
      ∃ c : ℝ, 1 ≤ c ∧ ∀ (k : ℕ) (a : Fin k → Fin r)
        (f : MvPolynomial (Vars ⊕ ι) K) (s : ℝ),
        ChartBound (K := L) X w (T f) s →
        ChartBound (K := L) X w
          (T (wordDeriv (fun i => zeroWordD (threeGridField V) i) a f)) (s * c ^ k) := by
    let V' := fun i l => T (V i l)
    let D' := zeroWordD (threeGridField V')
    have commute (i : Fin r) (f : MvPolynomial (Vars ⊕ ι) K) :
        T (zeroWordD (threeGridField V) i f) = D' i (T f) := by
      unfold D'
      rw [zeroWordD_apply, zeroWordD_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      have hv : T (threeGridField V i j) = threeGridField V' i j := by
        cases j with
        | inl u => exact map_zero T
        | inr u => rfl
      rw [hv]
      unfold T
      rw [pderiv_map]
    choose b hb hd using fun i => generatedDerivativeBound (K := L)
      (X : Vars ⊕ ι → MvPolynomial (Vars ⊕ ι) L) w hw
      (fun f => ⟨f, by rw [aeval_X_left]; rfl⟩) (D' i).toLinearMap.toAddMonoidHom
    let c := 1 + ∑ i, b i
    have hc : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb i)
    refine ⟨c, hc, ?_⟩
    intro k a f s h
    induction k generalizing f s with
    | zero => simpa [wordDeriv] using h
    | succ k ih =>
      rw [wordDeriv, pow_succ', ← mul_assoc]
      apply ih
      rw [commute]
      refine chartBound_deriv (D' (a 0)).toLinearMap.toAddMonoidHom
        (fun u => (D' (a 0)).map_algebraMap u) ?_ (zero_le_one.trans hc) ?_ h
      · intro u v
        change D' (a 0) (u*v) = D' (a 0) u * v + u * D' (a 0) v
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm v]
      · intro i
        have hle : b (a 0) ≤ c :=
          (Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ (a 0))).trans
            (le_add_of_nonneg_left zero_le_one)
        exact (hd (a 0) i).enlarge (mul_le_mul_of_nonneg_left hle (hw i).le)
  obtain ⟨M,hM,hB⟩ := words B
  obtain ⟨N,hN,hW⟩ := words W
  refine ⟨M,N,hM,hN,?_⟩
  intro q s X₀ R δ hq hx hR hδ hsmall dir hdir ev hev j n
  have hs := chartBound_nonneg (fun i => (hw i).le) hq
  have hX := chartBound_nonneg (fun i => (hw i).le) hx
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hn : 0 ≤ N := zero_le_one.trans hN
  have scalar (k : ℕ) : ChartBound (K := L) X w (T (C ((k.factorial : K)⁻¹))) ((p : ℝ)^k) := by
    unfold T
    rw [map_C, map_inv₀, map_natCast]
    exact (ChartBound.scalar (K := L) (X := X) (w := w) ((k.factorial : L)⁻¹)).enlarge
      (local_inverse_factorial_le p L k)
  have xp (k : ℕ) : ChartBound (K := L) X w (T (x ^ k)) (X₀ ^ k) := by
    rw [map_pow]
    induction k with
    | zero =>
      have one := ChartBound.scalar (K := L) (X := (X : Vars ⊕ ι → MvPolynomial (Vars ⊕ ι) L)) (w := w) (1:L)
      rw [map_one, norm_one] at one
      rw [pow_zero, pow_zero]
      exact one
    | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul hx
  have sumBound {α : Type} (S : Finset α) (f : α → L) (r : ℝ) (hr : 0 ≤ r)
      (hf : ∀ a, ‖f a‖ ≤ r) : ‖∑ a ∈ S, f a‖ ≤ r := by
    induction S using Finset.induction_on with
    | empty => simpa using hr
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (ultra _ _).trans (max_le (hf a) ih)
  let k := ∑ i, j i
  let price := (p : ℝ)^k * (((p : ℝ)^n * X₀^n * (s * M^n)) * N^k)
  have hprice : 0 ≤ price := by unfold price; positivity
  have term (a : Fin n → Fin m) :
      ‖ev (T (nodeDerivativePolynomial E
        (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) j))‖ ≤ price := by
    let f := C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q
    have hf : ChartBound (K := L) X w (T f) ((p : ℝ)^n * X₀^n * (s * M^n)) := by
      unfold f
      rw [map_mul, map_mul]
      exact ((scalar n).mul (xp n)).mul (hB n a q s hq)
    change ‖ev (T (nodeDerivativePolynomial E f j))‖ ≤ price
    unfold nodeDerivativePolynomial wordCoefficient
    rw [map_sum,map_sum]
    apply sumBound _ _ _ hprice
    intro b
    split
    · rw [map_mul]
      exact chartBound_eval ultra ev hev ((scalar k).mul (hW k b f _ hf))
    · simpa using hprice
  refine (mul_le_mul_of_nonneg_right
    (sumBound _ _ (price * R^n) (by positivity) ?_) (pow_nonneg hδ n)).trans ?_
  · intro a
    rw [norm_mul, norm_prod]
    apply mul_le_mul (term a) _ (by positivity) hprice
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun i : Fin n => ‖dir (slot (a i))‖) (g := fun _ => R)
      (fun i _ => norm_nonneg _) (fun i _ => hdir (a i)))
  · calc
      _ = s * (N * (p : ℝ)) ^ k * ((p : ℝ) * X₀ * M * R * δ) ^ n := by
        unfold price
        simp only [mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hsmall)
