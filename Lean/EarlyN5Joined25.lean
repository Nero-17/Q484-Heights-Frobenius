import EarlyN5Precision25
import EarlyN5Step25

namespace Q484.Unnumbered20

theorem earlyN5Joined25 {s : ℕ} {W : Fin s → Type}
    (words : ∀ j, Finset (W j)) (R : ℝ) (length : ∀ j, W j → ℕ)
    (K : ℕ) (count : ∀ j, ((words j).card : ℝ) ≤ 3 * R)
    (bounded : ∀ j, ∀ w ∈ words j, length j w ≤ K)
    {I X A : Type} [Fintype I] [NormedRing A] [NormOneClass A]
    (original changed : X → A) (B error : ℝ)
    (hb : 1 ≤ B) (he : 0 ≤ error)
    (ho : ∀ x, ‖original x‖ ≤ B) (hc : ∀ x, ‖changed x‖ ≤ B)
    (hd : ∀ x, ‖changed x - original x‖ ≤ error)
    (path : (∀ j, Option (↥(words j))) → List X)
    (hlen : ∀ p, (path p).length ≤ ∑ j, (p j).elim 1 (fun w => length j w.val))
    (endpoint : I → A → ℂ)
    (weight : I → (∀ j, Option (↥(words j))) → ℂ)
    (L : ℝ) (hl : 0 ≤ L)
    (lip : ∀ i p x y, ‖weight i p * (endpoint i x - endpoint i y)‖ ≤ L * ‖x - y‖) :
    Real.sqrt (∑ i, ‖(∑ p, weight i p * endpoint i ((path p).map changed).prod) -
      (∑ p, weight i p * endpoint i ((path p).map original).prod)‖ ^ 2) ≤
      Real.sqrt (Fintype.card I : ℝ) * ((3 * R + 1)^s *
        ((↑(s * max 1 K) : ℝ) * (L * B ^ (s * max 1 K)) * error)) := by
  have hB : 0 ≤ B := zero_le_one.trans hb
  have hn : 0 ≤ L * B ^ (s * max 1 K) := mul_nonneg hl (pow_nonneg hB _)
  refine earlyN5Precision25 words R length K count bounded original changed
    (fun f i p => endpoint i ((path p).map f).prod) weight _ error hn he ?_
  intro i p
  have h := (earlyN5Stations25 words R length K count bounded).2 p
  exact (earlyN5Step25 original changed B error hb he ho hc hd (path p)
    (s * max 1 K) ((hlen p).trans h) (endpoint i) (weight i p) L hl (lip i p)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hlen p)) hn) he)

end Q484.Unnumbered20
