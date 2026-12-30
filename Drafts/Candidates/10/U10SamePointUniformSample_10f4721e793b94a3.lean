import Q484.MixedFull.RealReceiveSample
import U10TrueProjection

namespace Q484.Mixed
set_option maxHeartbeats 5000000

open Q484.Local Q484.Smooth Q484.Tensor Q484.Scales Q484.MovingCompare Filter
open scoped Classical NumberField

theorem u10SamePointUniformSample :
open Q484 Q484.Local Q484.Tensor Q484.MovingCompare Q484.Mixed Q484.Scales Q484.Smooth Filter in
open scoped NumberField Classical in
∀ (vcount : ℕ) (M : ℕ → ℕ) (htop : Tendsto M atTop atTop) (gridPower : ℕ)
  (b₀ z : ℝ) (hz : b₀ + 5 ≤ z),
  ∀ᶠ n in atTop,
  let m := M n
  let radius := smoothR m
  ∀ {K L F Vars P J I R W : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    [NormedField F] [Algebra K F] [Fintype Vars] [DecidableEq Vars]
    (hcard : Fintype.card Vars = vcount) (places : Finset P) (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, L →+* Kv v) (point : ∀ v, Vars → Kv v)
    (Γp : Vars → F) (τ : ↥places → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F)
    (tensor : J → MvPolynomial Vars K) (h₀ : J → K)
    (poly : P → R → W → Matrix I I (MvPolynomial Vars L))
    (left : R → W → Matrix I I L) (degree : ℕ) (scale : ℝ),
    0 ≤ scale → (degree : ℝ) ≤ scale * radius^b₀ →
    (∀ v, Isometry (lift v)) →
    (∀ v x, lift v (embed v x) = τ v x) →
    (∀ v, lift v ∘ point v = Γp) →
    (∀ j, MvPolynomial.eval₂Hom (algebraMap K F) Γp (tensor j) = algebraMap K F (h₀ j)) →
    (∀ v r w x y, ‖τ v (left r w x y) - MvPolynomial.eval₂Hom (τ v).toRingHom Γp
      (poly v.val r w x y)‖ ≤ (2:ℝ)^(-30*scale)) →
    (∀ v ∈ places, ∃ D : Ideal (NumberField.RingOfIntegers L), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*radius^b₀*Real.log 2 ∧
      ∀ r w x y d, IdealClears D ((poly v r w x y).coeff d)) →
    (∀ v ∈ places, ∀ r w x y, (poly v r w x y).totalDegree ≤ degree) →
    (∀ v ∈ places, ∀ (ψ : L →+* ℂ) r w x y d,
      ‖ψ ((poly v r w x y).coeff d)‖ ≤ (2:ℝ)^(scale*radius^b₀)) →
    (∀ v j, MvPolynomial.eval (point v)
      (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) (tensor j))) =
        embed v (algebraMap K L (h₀ j))) ∧
    (∀ v r w x y, ‖embed v (left r w x y) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (poly v.val r w x y))‖ ≤
        (2:ℝ)^(-30*scale)) ∧
    ∀ v ∈ places, ∃ D : Ideal (NumberField.RingOfIntegers L), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*radius^(z-1)*Real.log 2 ∧
      ∀ (sz : ℕ) (grid : Vars → Fin sz → ℤ), (∀ a j, (grid a j).natAbs ≤ m^gridPower) →
      ∀ i : Vars → Fin sz,
      let left₁ := fun r w => (poly v r w).map (MvPolynomial.eval (fun a => (grid a (i a) : L)))
      (∀ r w x y, IdealClears D (left₁ r w x y)) ∧
      ∀ r w (ψ : L →+* ℂ) x y, ‖ψ (left₁ r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1)) := by
  intro vcount M htop gridPower b₀ z hz
  filter_upwards [realReceiveScale htop gridPower vcount hz,
    htop.eventually (eventually_ge_atTop 1),
    (smooth_top.comp htop).eventually (eventually_ge_atTop 1)] with n size hm hr
  intro m radius K L F Vars P J I R W _ _ _ _ _ _ _ _ hcard places Kv _ embed point Γp τ lift
    tensor h₀ poly left degree scale hscale hdegree hi hl hp ht he hpoly hd arch
  obtain ⟨htrue, transfer⟩ := Q484.OneEquation.u10TrueProjection
    Kv embed point Γp τ lift tensor h₀ hi hl hp ht
  refine ⟨htrue, ?_, ?_⟩
  · intro v r w x y
    exact (transfer v (left r w x y) (poly v.val r w x y)).trans_le (he v r w x y)
  · intro v hv
    obtain ⟨D, hD, cost, clear⟩ := hpoly v hv
    refine ⟨D, hD, cost.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hscale)
        (Real.log_nonneg (by norm_num))
    · intro sz grid hgrid i left₁
      constructor
      · intro r w x y
        exact waveIntegerNodeDen D (poly v r w x y) (fun a => grid a (i a)) (clear r w x y)
      · intro r w ψ x y
        have hb : 1 ≤ (m:ℝ)^gridPower := one_le_pow₀ (by exact_mod_cast (show 1 ≤ m from hm))
        have hx (a : Vars) : |(grid a (i a) : ℝ)| ≤ (m:ℝ)^gridPower := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact_mod_cast hgrid a (i a)
        have hM : 0 ≤ (2:ℝ)^(scale*radius^b₀) := by positivity
        have hs := size scale hscale degree hdegree
        rw [← hcard] at hs
        exact (sample_joint_arch ψ (poly v r w x y) (fun a => grid a (i a)) hM hb hx
          (fun d _ => arch v hv ψ r w x y d) (hd v hv r w x y)).trans hs

end Q484.Mixed
