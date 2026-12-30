import Q484.Quant.EventUpper

namespace Q484.Quant
set_option maxHeartbeats 4000000

theorem n15BinaryEventUpper :
open Q484.Stopping Q484.Main Finset in
open scoped Classical in
∀ {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (e : κ) (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
    (hqN : q ∣ N) (hd : ∀ p : ↥pool, p.val ∣ N) (F : Set (κ → ℤ))
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (γ : G → ((κ → ZMod N) ≃+ (κ → ZMod N)))
    (hγ : ∀ g p v, residueMap κ (hd p) (γ g v) = ρ p g (residueMap κ (hd p) v))
    {y β L a V : ℝ} (hy : 0 < y) (hl : 0 < L) (hp : ∀ p ∈ pool, y ≤ (p : ℝ))
    (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F),
    let r := ⌊Real.log 2 * y ^ β / Real.log y⌋₊
    let D := y ^ ((r : ℝ) / L)
    let βy := β + Real.log (Real.log 2) / Real.log y
    Q484.Quant.groupCount βy y = r ∧ Q484.Quant.stageD βy L y = D ∧
    (((univ.filter (fun g : G => D ^ L ≤
      (((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (z p))).map
        (γ g).toAddMonoidHom ⊔ (integralSolutions F).toAddSubgroup.map
        (reduceIntegral N)).index : ℝ))).card : ℝ) / (univ : Finset G).card ≤
      V * D ^ (-a) →
    ((univ.filter (fun g => complementEvent
      (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ r g z)).card : ℝ)
      / (univ : Finset G).card ≤ V * D ^ (-a)) := by
  classical
  intro κ G _ _ _ e pool _ N q _ hqN hd F B h ρ γ hγ y β L a V hy hl hp z
  intro r D βy
  have hr : groupCount βy y = r := by
    unfold groupCount
    by_cases h1 : y = 1
    · simp [r, h1]
    have hn := Real.log_ne_zero_of_pos_of_ne_one hy h1
    have hpow : y ^ βy = Real.log 2 * y ^ β := by
      rw [show βy = β + Real.log (Real.log 2) / Real.log y from rfl,
        Real.rpow_add hy, Real.rpow_def_of_pos hy (Real.log (Real.log 2) / Real.log y),
        mul_div_cancel₀ _ hn, Real.exp_log (Real.log_pos (by norm_num : (1:ℝ) < 2)), mul_comm]
    rw [hpow]
    rfl
  have hD : stageD βy L y = D := by
    unfold stageD
    rw [hr]
  refine ⟨hr, hD, ?_⟩
  have hbound := event_upper e pool hqN hd F B h ρ γ hγ
    (β := βy) (a := a) (V := V) hy hl hp z
  rw [hD, hr] at hbound
  exact hbound

end Q484.Quant
