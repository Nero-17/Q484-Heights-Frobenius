import N4PhysicalDiscFiveGrowth
import Q484.QuantFull.PolyTowerGrowth

open Q484.Mixed Q484.PositiveSection Q484.Scales Q484.Smooth Q484.Local Q484.Upper Filter
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem Q484.QuantTheta.n4PhysicalDiscFinalGrowth :
open Q484.Mixed Q484.Scales Q484.Smooth Q484.Upper Filter in
∀ {m aux : ℕ → ℕ} (scale : PaperScale m aux) (d₀ w count heightGrid : ℕ) (L δ : ℝ), 0 < δ →
  ∀ᶠ j in atTop,
  let R := smoothR (m j)
  let S := R^(d₀+w+50)
  ∀ P : ℝ, (m j:ℝ) ≤ P → P ≤ (m j:ℝ)^2 →
  let X := P*S^3
  ∀ (N D E k t bits d cut J : ℕ) (x M H : ℝ),
  Real.log (N:ℝ) ≤ R^2 → H ≤ R^w → x ≤ (m j:ℝ)*R^w →
  (D:ℝ)+1 ≤ X → (E:ℝ)+1 ≤ X → (k:ℝ) ≤ X → (t:ℝ) ≤ X →
  (bits:ℝ) ≤ X → (d:ℝ) ≤ X → ((cut+J:ℕ):ℝ) ≤ X → M ≤ 20*(X*S^2) →
  ∀ b₀ : ℕ, 6*(d₀+w+50)+131 ≤ b₀ →
  let G := (heightGrid:ℝ)*Real.log N
  let raw := M + (H + Real.log N)*D + Real.log (((D:ℝ)+1)^k)
  let mult := ((E:ℝ)+1)^t
  let bound := Real.exp (M + G*D + Real.log (((D:ℝ)+1)^k))
  let aa := polyGridBits (mult * bound)
  let recv := ((bits:ℝ)*Real.log 2 + (d:ℝ)*Real.log (max 1 L) + ((cut+J:ℕ):ℝ)*Real.log (1/δ)) / Real.log 2
  let sample := ⌈R^31⌉₊^2
  let cap := ⌈(x + sample * (raw + Real.log mult)) / Real.log 2⌉₊
  let A := (2*(count:ℝ)+2)*((sample:ℝ)+count+1)
  ((cap:ℝ)+(raw / Real.log 2 + recv + aa)+count*(sample:ℝ)^2+A)*Real.log 2 ≤ P*R^(b₀-1) ∧
  max (cap:ℝ) (recv+count*(sample:ℝ)^2) ≤ P*R^(b₀-1) ∧ aa+A ≤ P*R^(b₀-1) := by
  intro m aux scale d₀ w count heightGrid L δ hδ
  let a := d₀+w+50
  have ev (c : ℝ) : ∀ᶠ j in atTop, c ≤ smoothR (m j) :=
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop c)
  filter_upwards [scale.m_top.eventually letterLogSmooth,
    scale.m_top.eventually (eventually_ge_atTop 1), ev 300, ev heightGrid,
    ev (Real.log (max 1 L)), ev (-Real.log δ),
    Q484.QuantTheta.polyFinalGrowth scale ((6*a:ℕ):ℝ) count] with j hlog hm hr hg hl hd hf
  intro R S P hP hP' X N D E k t bits d cut J x M H hn hH hx hD hE hk ht hb hdeg hc hM b₀ hb₀ G raw mult bound aa recv sample cap A
  change 300 ≤ R at hr
  have hr₁ : 1 ≤ R := by linarith
  have hm₁ : 1 ≤ (m j:ℝ) := by exact_mod_cast hm
  have hp₁ := hm₁.trans hP
  have hp₀ := zero_lt_one.trans_le hp₁
  have hRS : R ≤ S := le_self_pow₀ hr₁ (by omega)
  have hS : 300 ≤ S := hr.trans hRS
  have hs := hr₁.trans hRS
  have hs₀ := zero_lt_one.trans_le hs
  have hS₃ : S ≤ S^3 := le_self_pow₀ hs (by decide)
  have hX : 1 ≤ X := hs.trans (hS₃.trans (le_mul_of_one_le_left (by positivity) hp₁))
  have hlogX : Real.log X ≤ S^2 := by
    unfold X
    rw [Real.log_mul hp₀.ne' (by positivity), Real.log_pow]
    have h := Real.log_le_log hp₀ hP'
    rw [Real.log_pow] at h
    norm_num at h ⊢
    nlinarith only [h,hlog.trans hRS,Real.log_le_sub_one_of_pos hs₀,hS]
  have hheight : H + Real.log N ≤ S := by
    have h1 := hH.trans (pow_le_pow_right₀ hr₁ (show w ≤ w+2 by omega))
    have h2 := hn.trans (pow_le_pow_right₀ hr₁ (show 2 ≤ w+2 by omega))
    have h3 : R^(w+3) ≤ S := pow_le_pow_right₀ hr₁ (by omega)
    rw [show w+3 = w+2+1 by omega, pow_succ] at h3
    nlinarith only [h1,h2,h3,hr,show 0 ≤ R^(w+2) by positivity]
  have hgrid : G ≤ S := by
    have h1 : G ≤ R * R^2 :=
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg heightGrid)).trans
        (mul_le_mul_of_nonneg_right hg (sq_nonneg R))
    exact h1.trans ((show R * R^2 = R^3 by ring).le.trans (pow_le_pow_right₀ hr₁ (by omega)))
  have hxx : x ≤ X*S^2 := by
    refine (hx.trans (mul_le_mul hP (show R^w ≤ S from pow_le_pow_right₀ hr₁ (by omega))
      (by positivity) hp₀.le)).trans ?_
    exact (mul_le_mul_of_nonneg_left hS₃ hp₀.le).trans
      (le_mul_of_one_le_right (zero_le_one.trans hX) (one_le_pow₀ hs))
  obtain ⟨h1,h2,h3,h4,h5⟩ := Q484.QuantTheta.n4PhysicalDiscFiveGrowth N D E k t bits d cut J
    X S x M H G L δ hX hs hlogX hD hE hk ht hb hdeg hc hxx hM hheight hgrid
    (hl.trans hRS) hδ (hd.trans hRS)
  have hbig : 100*(X*S^2) ≤ P*R^((6*a:ℕ):ℝ) := by
    rw [Real.rpow_natCast, Nat.mul_comm 6 a, pow_mul]
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (show 100 ≤ S by linarith) (by positivity : 0 ≤ X*S^2)).trans_eq ?_
    unfold X S a
    ring
  have hu : ((⌈((6*a:ℕ):ℝ)⌉₊+130:ℕ):ℝ) ≤ ((b₀-1:ℕ):ℝ) := by
    rw [Nat.ceil_natCast]
    exact Nat.cast_le.mpr (by unfold a; omega)
  obtain ⟨hc₀,hc₁,hc₂⟩ := hf P hp₁ x (raw + Real.log mult) (raw / Real.log 2 + recv + aa)
    recv aa (h1.trans hbig) (h2.trans hbig) (h3.trans hbig) (h4.trans hbig) (h5.trans hbig) _ hu
  rw [Real.rpow_natCast] at hc₀ hc₁ hc₂
  exact ⟨hc₀.trans (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])),hc₁,hc₂⟩
