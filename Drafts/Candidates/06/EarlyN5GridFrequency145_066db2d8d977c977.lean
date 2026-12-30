import Q484.Scales.CoordinateGrid
import Q484.Smooth.FlattenDigits
import Q484.Smooth.Kernel
namespace Q484.Smooth
open Filter Q484.Scales
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem earlyN5GridFrequency145 {m D : ℕ → ℕ} (h : PaperScale m D)
    {power d : ℕ} (hp : 2 ≤ power) (hd : 0 < d) :
    ∀ᶠ i in atTop,
      let M := m i
      let N := M^power
      let U := auxU power M
      let total := d^power * ⌈X M^3⌉₊^power
      let s := gridS power M
      let n := ⌊gridY M^3/2⌋₊
      ∀ {Ξ : Type} (encode : Fin (total*s) × Bool → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
        (digits : Fin (total*s) × Bool → ℤ → List Ξ),
      (∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * n → ∃ v : Fin power → ℤ,
        (∀ p q, (digitFactor M (v p) p q).natAbs ≤ M) ∧
        u = (∑ p, ∏ q, digitFactor M (v p) p q) ∧
        digits t u = (digitLetters M v).map (encode t)) →
      let r := fun j : Fin (total*s) => waveBit (m := total) (s := s) (j,false)
      ∃ table : Fin (total*s) × Bool → ℕ → Fin power → ℤ,
        ∀ z : Fin (total*s) → Bool, ∀ j, ∀ a ∈ waveIndices (gridY M),
          let t := (j,z j)
          let u := (2 : ℤ)^(r j) * kernelFreq n a
          u.natAbs < N ∧
          (∀ p q, (digitFactor M (table t a p) p q).natAbs ≤ M) ∧
          u = (∑ p, ∏ q, digitFactor M (table t a p) p q) ∧
          digits t u = (digitLetters M (table t a)).map (encode t) ∧
          (digits t u).length ≤ U := by
  classical
  filter_upwards [h.coordinate_grid (show 0 < power by omega) (pow_pos hd power)] with i hg
  intro M N U total s n Ξ encode digits hrep r
  have lengthBound : power*(3*2^power) ≤ U := hg.2.2.2.2.1
  have radius : 2^(s-1)*n < N := hg.2.2.2.2.2.2.2.2.1
  have get (t : Fin (total*s) × Bool) (a : ℕ) (ha : a ∈ waveIndices (gridY M)) :=
    hrep t ((2 : ℤ)^(waveBit t) * kernelFreq n a) (kernelFreq_scaled_le n a (waveBit t) ha)
  refine ⟨fun t a => if ha : a ∈ waveIndices (gridY M) then (get t a ha).choose else 0, ?_⟩
  intro z j a ha t u
  simp only [dif_pos ha]
  obtain ⟨hb,he,hw⟩ := (get t a ha).choose_spec
  refine ⟨?_, hb, he, hw, ?_⟩
  · have hj : r j < s :=
      ((finProdFinEquiv (m := total) (n := s)).symm j).2.isLt
    have hle : (2 : ℕ)^(r j)*n ≤ 2^(s-1)*n :=
      Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) (by omega))
    have hu : |u| ≤ (2 : ℤ)^(r j)*n := kernelFreq_scaled_le n a (r j) ha
    rw [← Int.natCast_natAbs] at hu
    exact lt_of_le_of_lt (by exact_mod_cast hu : u.natAbs ≤ 2^(r j)*n) (hle.trans_lt radius)
  · have eq : digits t u = (digitLetters M (get t a ha).choose).map (encode t) := hw
    rw [eq, List.length_map, digitLetters_length]
    exact lengthBound
end Q484.Smooth
