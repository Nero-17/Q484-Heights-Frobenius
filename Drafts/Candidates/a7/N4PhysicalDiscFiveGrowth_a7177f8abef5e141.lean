import Q484.QuantFull.PolyTowerGrowth
namespace Q484.QuantTheta
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem n4PhysicalDiscFiveGrowth : open Q484.Mixed in
∀ (N D E k t bits d cut J : ℕ) (X S x M H G L δ : ℝ),
  1 ≤ X → 1 ≤ S → Real.log X ≤ S^2 →
  (D:ℝ)+1 ≤ X → (E:ℝ)+1 ≤ X → (k:ℝ) ≤ X → (t:ℝ) ≤ X →
  (bits:ℝ) ≤ X → (d:ℝ) ≤ X → ((cut+J:ℕ):ℝ) ≤ X →
  x ≤ X*S^2 → M ≤ 20*(X*S^2) → H + Real.log N ≤ S → G ≤ S →
  Real.log (max 1 L) ≤ S → 0 < δ → -Real.log δ ≤ S →
  let raw := M + (H + Real.log N)*D + Real.log (((D:ℝ)+1)^k)
  let mult := ((E:ℝ)+1)^t
  let bound := Real.exp (M + G*D + Real.log (((D:ℝ)+1)^k))
  let aa := polyGridBits (mult * bound)
  let recv := ((bits:ℝ)*Real.log 2 + (d:ℝ)*Real.log (max 1 L) + ((cut+J:ℕ):ℝ)*Real.log (1/δ)) / Real.log 2
  x ≤ 100*(X*S^2) ∧ raw + Real.log mult ≤ 100*(X*S^2) ∧
    raw / Real.log 2 + recv + aa ≤ 100*(X*S^2) ∧
    recv ≤ 100*(X*S^2) ∧ aa ≤ 100*(X*S^2) := by
  intro N D E k t bits d cut J X S x M H G L δ hX hS hl hD hE hk ht hb hd hj hx hM hH hG hL hδ hδl raw mult bound aa recv
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hY : 0 ≤ X*S^2 := by positivity
  have hsq : S ≤ S^2 := by nlinarith
  have hlin (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ X) (hv : v ≤ S) :
      u*v ≤ X*S^2 :=
    (mul_le_mul_of_nonneg_left (hv.trans hsq) hu).trans
      (mul_le_mul_of_nonneg_right hu' (sq_nonneg S))
  have hc := polyLogPow hX hS hl hk (by simp : 1 ≤ (D:ℝ)+1) hD
  have hm : Real.log mult ≤ X*S^2 := polyLogPow hX hS hl ht (by simp : 1 ≤ (E:ℝ)+1) hE
  have hp := hlin D _ (by positivity) (by linarith only [hD]) hH
  have hg := hlin D _ (by positivity) (by linarith only [hD]) hG
  have hr : raw ≤ 22*(X*S^2) := by
    unfold raw
    linarith only [hM, hp, hc]
  have hmpos : 0 < mult := by unfold mult; positivity
  have hbp : 0 < bound := Real.exp_pos _
  have ha : aa ≤ 2*(23*(X*S^2)) := by
    apply polyBitsBound (mul_pos hmpos hbp) (by positivity)
    rw [Real.log_mul hmpos.ne' hbp.ne']
    unfold bound
    rw [Real.log_exp]
    linarith only [hm,hM,hg,hc]
  have hlo : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hup : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hdiv (u c : ℝ) (hp' : 0 ≤ c) (hu : u ≤ c*(X*S^2)) :
      u / Real.log 2 ≤ 2*c*(X*S^2) := by
    apply (div_le_iff₀ (by linarith only [hlo] : 0 < Real.log 2)).mpr
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*c*(X*S^2))
    linarith only [hmul,hu]
  have hr' := hdiv raw 22 (by norm_num) hr
  have hv : recv ≤ 2*3*(X*S^2) := by
    apply hdiv _ 3 (by norm_num)
    have h₁ := hlin bits _ (by positivity) hb (hup.trans hS)
    have h₂ := hlin d _ (by positivity) hd hL
    have h₃ := hlin (↑(cut+J : ℕ)) _ (by positivity) hj hδl
    rw [one_div, Real.log_inv]
    linarith only [h₁,h₂,h₃]
  exact ⟨by linarith only [hx,hY], by linarith only [hr,hm,hY],
    by linarith only [hr',hv,ha,hY], by linarith only [hv,hY], by linarith only [ha,hY]⟩
end Q484.QuantTheta
