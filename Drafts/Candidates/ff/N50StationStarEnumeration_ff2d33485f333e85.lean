import Q484.Spectral.StationDiameter
namespace Q484.Unnumbered20
open Q484.Spectral Real
open scoped Classical
set_option maxHeartbeats 3000000
theorem n50StationStarEnumeration : open Q484.Spectral in open scoped Classical in (∀ {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U),
  ∃ v : ℕ → ChainSites s,
    (∀ i : Fin s, v i.val = Sum.inr i) ∧
    v s = Sum.inl 0 ∧ v (s+1) = Sum.inl 1 ∧
    (∀ k < s+1, (0 : ℕ) ≤ k) ∧
    (∀ k < s+1, ∀ i ≤ k, v i ≠ v (k+1)) ∧
    (∀ a, ∃ i ≤ s+1, v i = a) ∧
    (∑ k ∈ Finset.range (s+1), cartesianLength (chainPosition s U (v 0)) (chainPosition s U (v (k+1)))) ≤ 3) := by
  intro s U hs hu hsU
  have hp : 0 < U := by linarith
  have h1 : 1 ≤ U := by linarith
  let p := chainPosition s U
  let root : ChainSites s := .inr ⟨0,hs⟩
  obtain ⟨_,_,hx,_,_⟩ := stationAbscissa_bounds hs (show 8 ≤ U by linarith) hsU
  have near (i : Fin s) :
      1/2 - (U^3)⁻¹ ≤ (p (.inr i)).1 ∧ (p (.inr i)).1 ≤ 1/2 ∧
      0 ≤ (p (.inr i)).2 ∧ (p (.inr i)).2 ≤ (U^3)⁻¹ := by
    obtain ⟨h0,hl,hr⟩ := hx i.val i.isLt
    refine ⟨hl,hr,?_,?_⟩
    · simp only [p,chainPosition,stationPoint]
      positivity
    · simp only [p,chainPosition,stationPoint]
      have hi : (U^20)⁻¹ ≤ (U^3)⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide : 3 ≤ 20))
      nlinarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (U^20)⁻¹), hi]
  have dist (i : Fin s) : cartesianLength (p root) (p (.inr i)) ≤ U⁻¹ := by
    obtain ⟨ha,hb,hc,hd⟩ := near ⟨0,hs⟩
    obtain ⟨he,hf,hg,hh⟩ := near i
    have small : 2*(U^3)⁻¹ ≤ U⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div U, div_le_div_iff₀ (by positivity) hp, one_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ U^2 by nlinarith) hp.le]
    unfold cartesianLength root
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hX : ((p (.inr ⟨0,hs⟩)).1 - (p (.inr i)).1)^2 ≤ ((U^3)⁻¹)^2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hY : ((p (.inr ⟨0,hs⟩)).2 - (p (.inr i)).2)^2 ≤ ((U^3)⁻¹)^2 :=
      sq_le_sq' (by linarith) (by linarith)
    nlinarith only [hX,hY,pow_le_pow_left₀ (by positivity) small 2,sq_nonneg ((U^3)⁻¹)]
  let v : ℕ → ChainSites s := fun i =>
    if h : i < s then Sum.inr ⟨i,h⟩ else if i = s then Sum.inl 0 else Sum.inl 1
  have vs (i : ℕ) (hi : i < s) : v i = Sum.inr ⟨i,hi⟩ := by simp [v,hi]
  have va : v s = Sum.inl 0 := by simp [v]
  have vb : v (s+1) = Sum.inl 1 := by simp [v]
  refine ⟨v, fun i => vs i.val i.isLt, va, vb, fun _ _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · intro k hk i hi
    by_cases hn : k+1 < s
    · rw [vs i (by omega), vs (k+1) hn]
      intro h
      have hh := congrArg Fin.val (Sum.inr.inj h)
      change i = k+1 at hh
      omega
    by_cases he : k+1 = s
    · rw [vs i (by omega), he, va]
      simp
    have he' : k+1 = s+1 := by omega
    rw [he', vb]
    by_cases hl : i < s
    · rw [vs i hl]
      simp
    rw [show i = s by omega, va]
    simp
  · intro a
    cases a with
    | inr j => exact ⟨j.val, by omega, vs j.val j.isLt⟩
    | inl j =>
      fin_cases j
      · exact ⟨s, by omega, va⟩
      · exact ⟨s+1, le_rfl, vb⟩
  · let f : ℕ → ℝ := fun k => cartesianLength (p (v 0)) (p (v (k+1)))
    change (∑ k ∈ Finset.range (s+1), f k) ≤ 3
    have part : (∑ k ∈ Finset.range (s-1), f k) ≤ 1 := by
      calc
        _ ≤ ∑ _k ∈ Finset.range (s-1), U⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          have hks := Finset.mem_range.mp hk
          have ht : k+1 < s := by omega
          unfold f
          rw [vs 0 hs, vs (k+1) ht]
          exact dist ⟨k+1,ht⟩
        _ = ((s-1 : ℕ) : ℝ) / U := by simp [div_eq_mul_inv]
        _ ≤ 1 := (div_le_one hp).mpr ((Nat.cast_le.mpr (Nat.sub_le s 1)).trans hsU)
    have edge (k : ℕ) : f k ≤ 1 := chainPosition_length_le hs hu hsU _ _
    have split : (∑ k ∈ Finset.range s, f k) =
        (∑ k ∈ Finset.range (s-1), f k) + f (s-1) := by
      simpa only [Nat.sub_add_cancel hs] using Finset.sum_range_succ f (s-1)
    rw [Finset.sum_range_succ, split]
    linarith only [part, edge (s-1), edge s]
end Q484.Unnumbered20
