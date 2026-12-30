import Q484.Scales.CoordinateGrid
namespace Q484.Smooth
open Filter Q484.Scales
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

theorem earlyN5GridPayment144 (payment : ∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500))
    (station : ∀ (payment : ∀ {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k),
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500))
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power),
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
        (p.map correction).sum + steps * ((N^total * H)/(8*U^500)))
    {m D : ℕ → ℕ} (h : PaperScale m D) {power d : ℕ} (hp : 2 ≤ power) (hd : 0 < d) :
    ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let total := d^power * ⌈X M^3⌉₊^power
      let steps := total * gridS power M
      let R₀ := smoothR M
      ∀ (H dim err : ℕ) (correction : Fin steps → ℕ),
        dim = N^total * H → (err : ℝ) * R₀^3 ≤ dim →
        let p := List.ofFn (fun j : Fin steps => j.rev)
        let fee := (waveIndices (gridY M)).card*(power*(3*2^power)*(dim / ⌊R₀⌋₊^3))
        0 < steps ∧ steps+1 ≤ U ∧ err ≤ dim / ⌊R₀⌋₊^3 ∧
        steps * ((N^total*H)/(8*U^500)) ≤ dim/(8*U^499) ∧
        (p.map (fun j => correction j + fee)).sum ≤
          (p.map correction).sum + dim/(8*U^499) := by
  filter_upwards [station payment h hp,
    h.coordinate_grid (show 0 < power by omega) (pow_pos hd power)] with i hs hg
  intro M N U total steps R₀ H dim err correction hdim price p fee
  have hstep : steps + 1 ≤ U := hg.2.2.2.2.2.1
  have hpos : 0 < steps := hg.2.2.2.2.2.2.1
  have hu : 0 < U := by omega
  obtain ⟨_,_,herr,_,hb⟩ := hs total H dim err steps correction hdim price
  have paid : steps * ((N^total*H)/(8*U^500)) ≤ dim/(8*U^499) := by
    rw [← hdim]
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*U^499)).mpr
    calc
      _ ≤ U * (dim/(8*U^500)) * (8*U^499) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : steps ≤ U))
      _ = (dim/(8*U^500)) * (8*U^500) := by
        conv_rhs => rhs; rw [pow_succ U 499]
        ac_rfl
      _ ≤ dim := Nat.div_mul_le_self _ _
  refine ⟨hpos,hstep,herr,paid,?_⟩
  simpa only [fee, waveIndices, Finset.card_range] using
    hb.trans (Nat.add_le_add_left paid _)
end Q484.Smooth
