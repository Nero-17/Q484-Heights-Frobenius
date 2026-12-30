import Q484.Scales.Dyadic
import EarlyN5StationWitness34

namespace Q484.Compression
open Filter
set_option maxHeartbeats 6000000

theorem earlyN5PaperGrid68 {seq deg : ℕ → ℕ} (scale : Q484.Scales.PaperScale seq deg)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ j in atTop,
      let m := seq j
      let s := Q484.Scales.gridS k m
      let n := ⌊Q484.Scales.smoothR m / 2⌋₊
      0 < m ∧ 1 ≤ k * (3 * 2^k) ∧
      s = Nat.log 2 ⌊((m^k : ℕ) : ℝ) / Q484.Scales.smoothR m ^ 20⌋₊ ∧
      (∀ b : ℕ, Nonempty (Fin (b*s) × Bool) ↔
        0 < b ∧ 2 * Q484.Scales.smoothR m ^ 20 ≤ (m : ℝ)^k) ∧
      ∀ b : ℕ, ∃ d : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
        ∀ (L : Type) (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L),
          let r := fun i : Fin (b*s) × Bool => ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val
          let digitsOf := fun (i : Fin (b*s) × Bool) (v : ℤ) =>
            (Q484.Smooth.digitLetters m (d i (v / (2 : ℤ)^(r i) + n).toNat)).map (encode i)
          (∀ i, ∀ a ∈ Finset.range (2*n+1),
            digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
              (Q484.Smooth.digitLetters m (d i a)).map (encode i)) ∧
          (∀ i, ∀ a ∈ Finset.range (2*n+1),
            (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k)) := by
  filter_upwards [scale.m_top.eventually (eventually_gt_atTop 0), scale.grid_dyadic hk] with j hm hc
  intro m s n
  have hr := Q484.Scales.smoothR_pos m
  have hr1 : 1 ≤ Q484.Scales.smoothR m := by
    unfold Q484.Scales.smoothR
    exact Real.one_le_rpow (by norm_num) (sq_nonneg _)
  have hy : 0 ≤ Q484.Scales.gridY m := by
    unfold Q484.Scales.gridY
    exact Real.rpow_nonneg (zero_le_one.trans hr1) _
  have hratio : 1 ≤ (m : ℝ)^k / Q484.Scales.smoothR m ^ 20 := by
    apply (one_le_div (pow_pos hr 20)).mpr
    exact (le_mul_of_one_le_left (pow_pos hr 20).le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := s))).trans hc.2
  have hs : s = Nat.log 2 ⌊((m^k : ℕ) : ℝ) / Q484.Scales.smoothR m ^ 20⌋₊ := by
    have e := Real.floor_logb_natCast (b := 2) (zero_le_one.trans hratio)
    rw [Int.log_of_one_le_right 2 hratio] at e
    unfold s Q484.Scales.gridS
    rw [Nat.cast_pow]
    simpa only [Nat.cast_ofNat, Int.floor_toNat, Int.toNat_natCast] using congrArg Int.toNat e
  have occupied (b : ℕ) : Nonempty (Fin (b*s) × Bool) ↔
      0 < b ∧ 2 * Q484.Scales.smoothR m ^ 20 ≤ (m : ℝ)^k := by
    have pos : 0 < s ↔ 2 * Q484.Scales.smoothR m ^ 20 ≤ (m : ℝ)^k := by
      rw [hs, Nat.cast_pow, Nat.log_pos_iff, Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)]
      norm_num [le_div_iff₀ (pow_pos hr 20)]
    rw [← pos]
    constructor
    · rintro ⟨⟨i, _⟩⟩
      have h : 0 < b*s := (Nat.zero_le i.val).trans_lt i.isLt
      constructor
      · by_contra hb
        simp [show b = 0 by omega] at h
      · by_contra hs'
        simp [show s = 0 by omega] at h
    · rintro ⟨hb, hs'⟩
      exact ⟨(⟨0, Nat.mul_pos hb hs'⟩, false)⟩
  refine ⟨hm, Nat.succ_le_of_lt (by positivity), hs, occupied, ?_⟩
  intro b
  have h := Q484.Unnumbered20.earlyN5StationWitness34 m k (m^k) b s
    (Q484.Scales.smoothR m) (Q484.Scales.gridY m) hm rfl hr1 hy
    (Q484.Scales.gridY_cube m).le hs
  rw [Q484.Scales.gridY_cube] at h
  exact Exists.elim h (fun d hd =>
    ⟨d, fun L encode => ⟨fun i a ha => (hd.2.2 L encode i a ha).1,
      fun i a ha => (hd.2.2 L encode i a ha).2⟩⟩)

end Q484.Compression
