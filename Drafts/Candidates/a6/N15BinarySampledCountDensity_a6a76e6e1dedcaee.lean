import Q484.QuantFull.StoppedCount

namespace Q484.QuantTheta
open Q484.Main Q484.Stopping Q484.Upper Q484.Quant Finset
open scoped Classical
set_option maxHeartbeats 4000000

theorem n15BinarySampledCountDensity :
open Q484.Main Q484.Stopping Q484.Upper Q484.QuantTheta Q484.Quant Finset in
open scoped Classical in
∀ {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ} {h : κ → ℂ}
    {rows : Set (κ → ℤ)} {P : Finset ℕ} [∀ l : ↥P, Fact l.val.Prime]
    {p k n q m : ℕ} (cond : ConditionedAt e h rows P p k n q)
    (hm : m = sampledIndex rows P q) [NeZero (m^k)]
    (hq : q ∣ m^k) (hd : ∀ l : ↥P, l.val ∣ m^k)
    {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    [Fintype (F ≃ₐ[K] F)] (act : (F ≃ₐ[K] F) →* CoordinateAut κ (m^k))
    {y β lam a : ℝ} (hy : 0 < y) (ha : 0 < a) (hp : ∀ l ∈ P, y ≤ (l : ℝ))
    (hr : 0 < ⌊Real.log 2 * y ^ β / Real.log y⌋₊),
    let r := ⌊Real.log 2 * y ^ β / Real.log y⌋₊
    let D := y ^ ((r : ℝ) / lam)
    (∀ S : AddSubgroup (κ → ZMod (m^k)), S.index = m →
      sampledBounds h m k (m^k) S →
      ∀ T : Finset (F ≃ₐ[K] F), (∀ γ ∈ T, γ ≠ 1 ∧ FrequencyBudget
        (S.map (act γ).toAddEquiv.toAddMonoidHom)
        ((integralSolutions rows).toAddSubgroup.map (reduceIntegral (m^k))) (⌈y⌉₊ ^ r)) →
        (T.card : ℝ) < ((⌈D⌉₊ : ℝ) ^ (-a)) * (Module.finrank ℚ F : ℝ)) →
    ∀ (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
      (hB : ∀ l, IsCompl (reducedEquationLattice l.val rows) (B l))
      (z : ∀ l, B l →ₗ[ZMod l.val] reducedEquationLattice l.val rows),
    ((univ.filter (fun g : F ≃ₐ[K] F => complementEvent
      (fun l : ↥P => reducedEquationLattice l.val rows) B hB
      (fun l => reduceRepresentation (hd l) act) r g z)).card : ℝ) /
      (univ : Finset (F ≃ₐ[K] F)).card ≤ (Module.finrank ℚ K : ℝ) * D ^ (-a) := by
  classical
  intro κ _ _ e h rows P _ p k n q m cond hm _ hq hd K F _ _ _ _ _ _ _ _ _ act y β lam a hy ha hp hr
  intro r D count B hB z
  obtain ⟨hi, _, hbound⟩ := indexedSamples cond hm hq hd B hB z
  have deg : (Module.finrank ℚ F : ℝ) =
      (Module.finrank ℚ K : ℝ) * (Fintype.card (F ≃ₐ[K] F) : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank ℚ K F, Nat.cast_mul]
  have bound := actual_event_upper e P hq hd rows B hB act r z ⌈y⌉₊ hr
    (Nat.ceil_pos.mpr hy) (fun l hl => Nat.ceil_le.mpr (hp l hl))
    ((⌈D⌉₊ : ℝ) ^ (-a)) _ _ deg (count _ hi hbound)
  refine bound.le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hD : 0 < D := Real.rpow_pos_of_pos hy _
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hD.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hD a)
    (Real.rpow_le_rpow hD.le (Nat.le_ceil _) ha.le)

end Q484.QuantTheta
