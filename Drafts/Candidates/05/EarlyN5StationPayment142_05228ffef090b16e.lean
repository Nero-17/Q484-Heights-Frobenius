import Q484.Scales.CoordinateGrid
namespace Q484.Smooth
open Filter Q484.Scales
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem earlyN5StationPayment142 (payment : ∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500))
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power) :
    ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let R₀ := smoothR M
      let n := ⌊gridY M^3/2⌋₊
      ∀ (total H dim err steps : ℕ) (correction : Fin steps → ℕ),
      dim = N^total * H → (err : ℝ) * R₀^3 ≤ dim →
      let p := List.ofFn (fun j : Fin steps => j.rev)
      let fee := (2*n+1)*(power*(3*2^power)*(dim / ⌊R₀⌋₊^3))
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧ err ≤ dim / ⌊R₀⌋₊^3 ∧
      fee ≤ (N^total * H)/(8*U^500) ∧
      (p.map (fun j => correction j + fee)).sum ≤
        (p.map correction).sum + steps * ((N^total * H)/(8*U^500)) := by
  filter_upwards [payment h (k := power) (by omega)] with i hi
  intro M N U R₀ n total H dim err steps correction hd price p fee
  obtain ⟨_,_,_,hf,hle,ht⟩ := hi
  obtain ⟨herr,hfee⟩ := ht dim err price
  have charge : fee ≤ (N^total * H)/(8*U^500) := by
    rw [← hd]
    exact hfee
  refine ⟨hf, hle, herr, charge, ?_⟩
  have split (q : List (Fin steps)) :
      (q.map (fun j => correction j + fee)).sum = (q.map correction).sum + q.length * fee := by
    induction q with
    | nil => simp
    | cons j q ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
      omega
  rw [split, show p.length = steps by simp [p]]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left steps charge) _

end Q484.Smooth
