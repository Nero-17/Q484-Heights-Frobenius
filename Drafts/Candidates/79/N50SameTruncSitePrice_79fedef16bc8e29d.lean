import Q484.Unnumbered20.OriginalShared
import Q484.Spectral.Identity
import Q484.Unnumbered.AppBUniformPriceN7
import N50ProfileStrongTail

namespace Q484.Unnumbered20
open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.Criterion Q484.Unnumbered Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem n50SameTruncSitePrice : open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.Criterion Q484.Unnumbered Q484.Unnumbered20 Real in
open scoped Classical in
∀ {s d t b q : ℕ} {U W P threshold : ℝ},
  Q484.MovingCompare.CostProfile U W q P threshold → 40 ≤ U → (b : ℝ) ≤ W → 0 < d →
  ∀ (trunc : ChainEntries s d t → ℝ) (G : StationStreams s d t → ℝ),
  (∀ z, ∃ n : ℤ, trunc z = (n : ℝ) / 2 ^ b) →
  (∀ z, ∃ n : ℤ, G z = 2 ^ q * (n : ℝ)) →
  frob (identityPower s d t ∘ streamEntries s d t - trunc ∘ streamEntries s d t - G) ≤ (2 : ℝ)^(-(U^350)) →
  let Y := originalIndicator (@edgeSupport s t) (edgeAlphabet d) (siteBasis s d t) (incidentEquiv s d t)
  let Z := trunc ∘ (groupLegs s d t).symm
  let Gsite := (G ∘ (streamEntries s d t).symm) ∘ (groupLegs s d t).symm
  (∀ z, ∃ n : ℤ, Z z = (n : ℝ) / 2 ^ b) ∧
  (∀ z, ∃ n : ℤ, Gsite z = 2 ^ q * (n : ℝ)) ∧ 0 < q ∧
  (log (1+3*(frob (Y-Z-Gsite) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))) * U^101 ≤ 1 := by
  intro s d t b q U W P threshold cost hu hb hd trunc G hZ hG hr Y Z Gsite
  refine ⟨fun z => hZ _, fun z => hG _, cost.hq, ?_⟩
  have num : frob (Y - Z - Gsite) =
      frob (identityPower s d t ∘ streamEntries s d t - trunc ∘ streamEntries s d t - G) := by
    unfold Y Z Gsite
    convert original_shared_error s d t trunc G using 2 <;> exact Subsingleton.elim _ _
  have den : frob Y = frob (identityPower s d t) := by
    unfold Y
    rw [original_shared_identity]
    convert frob_relabel (groupLegs s d t).symm (identityPower s d t) using 2 <;>
      exact Subsingleton.elim _ _
  have ratio : frob (Y - Z - Gsite) / frob Y ≤ (2 : ℝ)^(-(U^350)) := by
    rw [num, den]
    exact (div_le_self (sqrt_nonneg _) (identityPower_frob s d t hd)).trans hr
  have tail := n50ProfileStrongTail cost hu hb
  exact appBRhoBoundN7 (by linarith : 2 ≤ U)
    (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) cost.hq
    (tail.2.1 _ ratio) tail.2.2

end Q484.Unnumbered20
