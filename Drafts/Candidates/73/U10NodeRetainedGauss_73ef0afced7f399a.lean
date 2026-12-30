import Q484.Local.DiscLetterGauss
import Q484.Arch.ShiftedJet

theorem Q484.Mixed.u10NodeRetainedGauss :
    ∀ {F K L I X Y W : Type} [Field F] [NormedField K] [NormedField L] [DecidableEq I]
    {l J : ℕ} (S : Finset (Fin l → ℕ)) (hj : ∀ j ∈ S, (∑ u, j u) ≤ J)
    (idx : Y ≃ I × ↥S) (Φ : Equiv.Perm I) (keep : I → Prop)
    (reject : Finset Y) (hkeep : ∀ i ∉ reject, keep (Φ (idx i).1))
    (embed : F →+* K) (φ : K →+* L) (σ : F →+* L)
    (hφ : Isometry φ) (he : ∀ x, φ (embed x) = σ x)
    (ultra : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (q : W → MvPolynomial X F) (coords : I → X → (Fin l → ℕ) → F)
    (δ H M size : ℝ) (hd : 0 < δ) (hδ : δ ≤ 1) (hH : 1 ≤ H)
    (hc : ∀ x, keep (Φ x) → ∀ u k, ‖σ (coords x u k)‖ * δ^(∑ i, k i) ≤ H)
    (hq : ∀ w m, ‖σ ((q w).coeff m)‖ ≤ M)
    (budget : ∀ w, M * H^(q w).totalDegree / δ^J ≤ (2:ℝ)^size),
    let marked := fun w x => Q484.Local.letterCoeff (q w) (coords x)
    let Z₀ := fun w => Q484.Arch.shiftedJet S idx 1 (marked w)
    ∀ w i, i ∉ reject → ∀ j, ‖embed (Z₀ w i j)‖ ≤ (2:ℝ)^size := by
  intro F K L I X Y W _ _ _ _ l J S hj idx Φ keep reject hkeep embed φ σ hφ he ultra
  intro q coords δ H M size hd hδ hH hc hq budget marked Z₀ w i hi j
  have hn (z : F) : ‖embed z‖ = ‖σ z‖ := by
    simpa only [map_zero, dist_zero_right, he] using (hφ.dist_eq (embed z) 0).symm
  rw [hn]
  simp only [Z₀, Q484.Arch.shiftedJet, Matrix.of_apply]
  split
  next h =>
      have hbase : (idx i).1 = (idx j).1 := h.1
      have hk := hkeep i hi
      rw [hbase] at hk
      have hdeg : (∑ u, ((idx i).2.val - (idx j).2.val) u) ≤ J :=
        (Finset.sum_le_sum (fun u _ => Nat.sub_le ((idx i).2.val u) ((idx j).2.val u))).trans
          (hj _ (idx i).2.property)
      refine le_trans ?_ (budget w)
      rw [le_div_iff₀ (pow_pos hd J)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hδ hdeg)
        (norm_nonneg _)).trans (Q484.Local.discLetterGauss σ ultra (q w) (coords (idx j).1)
          hd.le hH (hc _ hk) (hq w) ((idx i).2.val - (idx j).2.val))
  next =>
    rw [map_zero, norm_zero]
    positivity
