import EarlyN5Joined25
import EarlyN5PathLength25

namespace Q484.Unnumbered20

theorem earlyN5SameTable25 {s : ℕ} {W : Fin s → Type} {I X A : Type}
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
    (lip : ∀ i p x y, ‖weight i p * (endpoint i x - endpoint i y)‖ ≤ L * ‖x - y‖) :
    let path := fun p : ∀ j, Option (↥(words j)) =>
      (List.ofFn (fun j => (p j).elim [correction j] (fun w => letters j w.val))).flatten
    Real.sqrt (∑ i, ‖(∑ p, weight i p * endpoint i ((path p).map changed).prod) -
      (∑ p, weight i p * endpoint i ((path p).map original).prod)‖ ^ 2) ≤
      Real.sqrt (Fintype.card I : ℝ) * ((3 * R + 1)^s *
        ((↑(s * max 1 K) : ℝ) * (L * B ^ (s * max 1 K)) * error)) := by
  intro path
  exact earlyN5Joined25 words R (fun j w => (letters j w).length) K count bounded
    original changed B error hb he ho hc hd path
    (fun p => (earlyN5PathLength25 words letters correction p).le) endpoint weight L hl lip

end Q484.Unnumbered20
