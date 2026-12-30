import Q484.CompareFull.InstallBudget
import Q484.Smooth.GlobalShiftPrecision
import Q484.Smooth.GlobalShiftRankBudget

namespace Q484.CompareFull
open Q484.Scales Q484.Stopping Q484.Smooth Filter
set_option maxHeartbeats 4000000

theorem earlyN5InstallRank105
    (floorRank : ∀ {G : Type} [Fintype G] {d J bad : ℕ} {x C : ℝ}
      (hx : 8 ≤ x) (hc : 2^22*C ≤ x)
      (hb : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G))
      (hsize : ⌈x⌉₊^8 ≤ Fintype.card G),
      (Fintype.card G / ⌈x⌉₊^8) * ⌈x⌉₊^8 ≤ Fintype.card G ∧
      bad ≤ (Fintype.card G / ⌈x⌉₊^8) * (jetIndices d J).card)
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (C : ℝ) :
    ∀ᶠ i in atTop,
      let m := seq i
      let R := smoothR m
      let β := Fin ⌈X m ^ 3⌉₊
      ∀ {G : Type} [Fintype G] [NeZero (m^k)] [Nonempty β]
        (q : Fin k × β → G → Fin d → ZMod (m^k))
        (_hq : ∀ r, Function.Bijective (q r)) {J bad : ℕ},
        (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J × G) →
        (Fintype.card G / ⌈R⌉₊^8) * ⌈R⌉₊^8 ≤ Fintype.card G ∧
        bad ≤ (Fintype.card G / ⌈R⌉₊^8) * (jetIndices d J).card ∧
        4 * ⌈R⌉₊^3 * Fintype.card (Fin k × β) ≤ ⌈R⌉₊^8 := by
  filter_upwards [principalInstallBudget scale hk hd C] with i h
  intro m R β G _ _ nb q hq J bad hb
  obtain ⟨hx,hc,hn,hedge,_,hm,_⟩ := h
  obtain ⟨b⟩ := nb
  have hg : Fintype.card G = (m^k)^d := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Fintype.card_congr (Equiv.ofBijective (q (⟨0,by omega⟩,b)) (hq _))
  have hr : 2 ≤ ⌈R⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ R by linarith).trans (Nat.le_ceil R)
  have hs : ⌈R⌉₊^8 ≤ Fintype.card G := by
    rw [hg]
    calc
      _ ≤ ⌈R⌉₊^19 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2 * ⌈R⌉₊^19 := by omega
      _ ≤ 2 * ⌈R⌉₊^19 * (k*m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hm)
      _ ≤ m^k := hedge
      _ ≤ (m^k)^d := Nat.le_self_pow hd.ne' _
  obtain ⟨ha,hb'⟩ := floorRank hx hc hb hs
  exact ⟨ha,hb',globalShift_register_budget hr hn⟩

end Q484.CompareFull
