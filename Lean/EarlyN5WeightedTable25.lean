import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5WeightedTable25 (weightCount : ∀ {s : ℕ} (x R : ℝ) (hx : 0 ≤ x)
    (hR : 1 ≤ R) (hscale : x^3 ≤ R) (w : Fin s → ℕ → ℂ)
    (hw : ∀ j k, k ∈ Finset.range (2*⌊x^3/2⌋₊+1) → ‖w j k‖ ≤ 1),
    let words := Finset.range (2*⌊x^3/2⌋₊+1)
    (words.card : ℝ) ≤ 3 * R ∧
    (Fintype.card (Fin s → Option (↥words)) : ℝ) ≤ (3 * R + 1)^s ∧
    ∀ p : Fin s → Option (↥words),
      ‖(List.ofFn (fun j => (p j).elim (1 : ℂ) (fun k => w j k.val))).prod‖ ≤ 1)
    (sameTable : ∀ {s : ℕ} {W : Fin s → Type} {I X A : Type}
    [Fintype I] [NormedRing A] [NormOneClass A]
    (words : ∀ j, Finset (W j)) (letters : ∀ j, W j → List X)
    (correction : Fin s → X) (R : ℝ) (K : ℕ)
    (count : ∀ j, ((words j).card : ℝ) ≤ 3 * R)
    (bounded : ∀ j, ∀ w ∈ words j, (letters j w).length ≤ K)
    (original changed : X → A) (B error : ℝ)
    (hb : 1 ≤ B) (he : 0 ≤ error)
    (ho : ∀ x, ‖original x‖ ≤ B) (hc : ∀ x, ‖changed x‖ ≤ B)
    (hd : ∀ x, ‖changed x - original x‖ ≤ error)
    (endpoint : I → A → ℂ)
    (weight : I → (∀ j, Option (↥(words j))) → ℂ)
    (L : ℝ) (hl : 0 ≤ L)
    (lip : ∀ i p x y, ‖weight i p * (endpoint i x - endpoint i y)‖ ≤ L * ‖x - y‖),
    let path := fun p : ∀ j, Option (↥(words j)) =>
      (List.ofFn (fun j => (p j).elim [correction j] (fun w => letters j w.val))).flatten
    Real.sqrt (∑ i, ‖(∑ p, weight i p * endpoint i ((path p).map changed).prod) -
      (∑ p, weight i p * endpoint i ((path p).map original).prod)‖ ^ 2) ≤
      Real.sqrt (Fintype.card I : ℝ) * ((3 * R + 1)^s *
        ((↑(s * max 1 K) : ℝ) * (L * B ^ (s * max 1 K)) * error)))
    {s : ℕ} {I X A : Type} [Fintype I] [NormedRing A] [NormOneClass A]
    (x R : ℝ) (hx : 0 ≤ x) (hR : 1 ≤ R) (hscale : x^3 ≤ R)
    (w : Fin s → ℕ → ℂ)
    (hw : ∀ j k, k ∈ Finset.range (2*⌊x^3/2⌋₊+1) → ‖w j k‖ ≤ 1)
    (letters : Fin s → ℕ → List X) (correction : Fin s → X) (K : ℕ)
    (bounded : ∀ j, ∀ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), (letters j k).length ≤ K)
    (original changed : X → A) (B error : ℝ)
    (hb : 1 ≤ B) (he : 0 ≤ error)
    (ho : ∀ x, ‖original x‖ ≤ B) (hc : ∀ x, ‖changed x‖ ≤ B)
    (hd : ∀ x, ‖changed x - original x‖ ≤ error)
    (endpoint : I → A → ℂ) (L : ℝ) (hl : 0 ≤ L)
    (lip : ∀ i x y, ‖endpoint i x - endpoint i y‖ ≤ L * ‖x - y‖) :
    let words := Finset.range (2*⌊x^3/2⌋₊+1)
    let weight := fun p : Fin s → Option (↥words) =>
      (List.ofFn (fun j => (p j).elim (1 : ℂ) (fun k => w j k.val))).prod
    let path := fun p : Fin s → Option (↥words) =>
      (List.ofFn (fun j => (p j).elim [correction j] (fun k => letters j k.val))).flatten
    Real.sqrt (∑ i, ‖(∑ p, weight p * endpoint i ((path p).map changed).prod) -
      (∑ p, weight p * endpoint i ((path p).map original).prod)‖ ^ 2) ≤
      Real.sqrt (Fintype.card I : ℝ) * ((3 * R + 1)^s *
        ((↑(s * max 1 K) : ℝ) * (L * B ^ (s * max 1 K)) * error)) := by
  intro words weight path
  have counts := weightCount x R hx hR hscale w hw
  refine sameTable (s := s) (W := fun _ => ℕ) (fun _ => words) letters correction R K
    (fun _ => counts.1) bounded original changed B error hb he ho hc hd endpoint
    (fun _ p => weight p) L hl ?_
  intro i p u v
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (counts.2.2 p)).trans (lip i u v)

end Q484.Unnumbered20
