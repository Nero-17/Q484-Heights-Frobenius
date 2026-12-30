import Q484.Unnumbered20.NormalOverhead
import Q484.Unnumbered20.SharedSaving
import U29LaurentNodePrice
namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper
open Real
open scoped Classical
set_option maxHeartbeats 3500000

theorem weightedOutput086 {S J : Type} [Fintype S] [Nontrivial S] [Fintype J] [Nonempty J]
    (D : S → Type) [∀ i, Fintype (D i)] (G : OrdinarySystem S)
    (Z : (∀ i, D i) → ℂ) (w : J → ℂ) (V : J → (∀ i, D i) → ℂ)
    (expand : Z = ∑ j, w j • V j)
    {a base : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ base)
    (price : 0 < a → ∀ j, G.value D (V j) ≤ exp (base * log 2 / a)) :
    a * (log (G.value D Z) / log 2) ≤ base + a * (log (Fintype.card J) / log 2) := by
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul, add_zero]
    exact hb
  rcases (G.nonneg D Z).eq_or_lt with hz | hv
  · have hcard : (1 : ℝ) ≤ Fintype.card J := by
      exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
    rw [← hz, log_zero, zero_div, mul_zero]
    exact add_nonneg hb (mul_nonneg ha (div_nonneg (log_nonneg hcard) (log_nonneg (by norm_num))))
  have hsum : G.value D Z ≤ ∑ j, G.value D (w j • V j) := by
    rw [expand]
    exact spectral_sum_le (fun j => w j • V j) (G.value D) (G.value (fun i => J × D i))
      (G.mono D _) (G.add D J)
  exact log_sum_cost a base _ (fun j => G.value D (w j • V j)) hp hv hsum
    (fun j => (G.scalar D (w j) (V j)).trans (price hp j))

theorem weightedOutputLinear086 {S J : Type} [Fintype S] [Nontrivial S] [Fintype J] [Nonempty J]
    (D : S → Type) [∀ i, Fintype (D i)] (G : OrdinarySystem S)
    (Z : (∀ i, D i) → ℂ) (w : J → ℂ) (V : J → (∀ i, D i) → ℂ)
    (expand : Z = ∑ j, w j • V j)
    {a base L c U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ base) (hL : a ≤ L)
    (price : 0 < a → ∀ j, G.value D (V j) ≤ exp (base * log 2 / a))
    (nodes : (Fintype.card J : ℝ) ≤ exp (c * U * log 2)) :
    a * (log (G.value D Z) / log 2) ≤ base + L * c * U := by
  have hcard : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have ht : log (Fintype.card J) / log 2 ≤ c * U := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    exact (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one hcard)).mpr nodes
  rw [mul_assoc L c U]
  exact (weightedOutput086 D G Z w V expand ha hb price).trans
    (add_le_add le_rfl (mul_le_mul hL ht
      (div_nonneg (log_nonneg hcard) (log_nonneg (by norm_num))) (ha.trans hL)))
end Q484.Unnumbered20
