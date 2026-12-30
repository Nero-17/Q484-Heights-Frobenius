import Q484.Mixed.SeriesProduct
import Q484.HeightGrid.JetTail

namespace Q484.HeightGrid
open Q484.Mixed MvPolynomial

section
variable {α V F L : Type} [Field F] [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
private theorem n17LayerGain (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (φ : MvPolynomial V F →+* L)
    (P Q : ℕ → MvPolynomial V F) {a b : L} {A B : ℝ}
    (hp : HasSum (fun i => φ (P i)) a) (hq : HasSum (fun i => φ (Q i)) b)
    (hP : ∀ i : ℕ, ‖φ (P i)‖ ≤ A * r ^ i)
    (hQ : ∀ i : ℕ, ‖φ (Q i)‖ ≤ B * r ^ i) :
    HasSum (fun h => φ (layerProduct P Q h)) (a * b) ∧
    ∀ h : ℕ, ‖φ (layerProduct P Q h)‖ ≤ A * B * r ^ h := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hP 0)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hQ 0)
  have geo := summable_geometric_of_lt_one hr hr1
  have sp : Summable (fun i => ‖φ (P i)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hP (geo.mul_left A)
  have sq : Summable (fun i => ‖φ (Q i)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hQ (geo.mul_left B)
  constructor
  · have hs := hasSum_sum_range_mul_of_summable_norm
      (f := fun i => φ (P i)) (g := fun i => φ (Q i)) sp sq
    rw [hp.tsum_eq, hq.tsum_eq] at hs
    simpa only [layerProduct, map_sum, map_mul] using hs
  · intro h
    rw [layerProduct, map_sum]
    suffices ∀ s : Finset ℕ, s ⊆ Finset.range (h + 1) →
        ‖∑ i ∈ s, φ (P i * Q (h - i))‖ ≤ A * B * r ^ h from
      this _ (Finset.Subset.refl _)
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty, norm_zero]; positivity
    | @insert i s hi ih =>
      intro sub
      have his : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp
        (sub (Finset.mem_insert_self _ _)))
      rw [Finset.sum_insert hi]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (ih (fun j hj => sub (Finset.mem_insert_of_mem hj))))
      rw [map_mul, norm_mul]
      refine (mul_le_mul (hP i) (hQ (h - i)) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le his]

private theorem n17SeriesGain (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (S : Finset α) (P : α → ℕ → MvPolynomial V F) (φ : MvPolynomial V F →+* L) (a : α → L) (A : α → ℝ)
    (hs : ∀ i ∈ S, HasSum (fun h => φ (P i h)) (a i))
    (hb : ∀ i ∈ S, ∀ h : ℕ, ‖φ (P i h)‖ ≤ A i * r ^ h) :
    HasSum (fun h => φ (seriesProduct S P h)) (∏ i ∈ S, a i) ∧
    ∀ h : ℕ, ‖φ (seriesProduct S P h)‖ ≤ (∏ i ∈ S, A i) * r ^ h := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    constructor
    · refine (hasSum_ite_eq (0 : ℕ) (1 : L)).congr_fun ?_
      intro h
      by_cases hh : h = 0
      · simp [hh]
      · simp [hh]
    · intro h
      by_cases hh : h = 0
      · simp [hh]
      · rw [seriesProduct_empty, ite_eq_right hh, map_zero, norm_zero]
        positivity
  | @insert i S hi ih =>
    obtain ⟨hs', hb'⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    rw [seriesProduct_insert S P hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact n17LayerGain r hr hr1 φ _ _ (hs i (Finset.mem_insert_self _ _)) hs'
      (hb i (Finset.mem_insert_self _ _)) hb'


end

theorem n17RealGain : ∀ {F V K α : Type} [Field F] [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [DecidableEq α]
    (S : Finset α) (P : α → ℕ → MvPolynomial V F) (φ : MvPolynomial V F →+* K)
    (a : α → K) (B : α → ℝ) (gain C₁ budget extractionBits : ℝ),
    0 < gain → 0 ≤ budget → 41 ≤ gain * C₁ →
    (∀ i ∈ S, 0 ≤ B i) →
    (∏ i ∈ S, B i) * (2 : ℝ) ^ extractionBits ≤ (2 : ℝ) ^ budget →
    (∀ i ∈ S, HasSum (fun h => φ (P i h)) (a i)) →
    (∀ i ∈ S, ∀ h : ℕ, ‖φ (P i h)‖ ≤ B i * ((2 : ℝ) ^ (-gain)) ^ h) →
    HasSum (fun h => φ (Q484.Mixed.seriesProduct S P h)) (∏ i ∈ S, a i) ∧
    (∀ h : ℕ, ‖φ (Q484.Mixed.seriesProduct S P h)‖ ≤ (∏ i ∈ S, B i) * ((2 : ℝ) ^ (-gain)) ^ h) ∧
    ‖(∏ i ∈ S, a i) - φ (Q484.HeightGrid.jetCut (Q484.Mixed.seriesProduct S P) ⌈C₁ * budget⌉₊)‖ * (2 : ℝ) ^ extractionBits ≤ (2 : ℝ) ^ (-40 * budget) := by
  intro F V K α _ _ _ _ _ S P φ a B gain C₁ budget extractionBits hg hp hscale hB hcost hs hb
  have hr : 0 ≤ (2 : ℝ) ^ (-gain) := by positivity
  have hr1 : (2 : ℝ) ^ (-gain) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hg)
  obtain ⟨hseries, hcoeff⟩ := n17SeriesGain _ hr hr1 S P φ a B hs hb
  refine ⟨hseries, hcoeff, ?_⟩
  have ht := (jetCut_error (fun x y : K => IsUltrametricDist.norm_add_le_max x y)
    (seriesProduct S P) φ ⌈C₁ * budget⌉₊ (∏ i ∈ S, B i) _
    (Finset.prod_nonneg hB) hr hr1.le hcoeff _ hseries).1
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2 : ℝ) ^ extractionBits)).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hcost (pow_nonneg hr _)).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hceil := mul_le_mul_of_nonneg_left (Nat.le_ceil (C₁ * budget)) hg.le
  have hprod := mul_le_mul_of_nonneg_right hscale hp
  push_cast
  nlinarith

end Q484.HeightGrid
