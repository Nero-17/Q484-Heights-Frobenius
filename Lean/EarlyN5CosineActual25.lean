import EarlyN5WeightedActual25
import Q484.Smooth.FourierTest

namespace Q484.Unnumbered20

theorem earlyN5CosineActual25 {s m b : ℕ} {I X A : Type} [Fintype I] [NormedRing A] [NormOneClass A]
    (x R : ℝ) (hx : 0 ≤ x) (hR : 1 ≤ R) (hscale : x^3 ≤ R)
    (t : Fin s → Fin (m*b) × Bool)
    (registerWord : Fin s → ℤ → List X) (correction : Fin s → X) (K : ℕ)
    (bounded : ∀ j, ∀ k ∈ Finset.range (2*⌊x^3/2⌋₊+1),
      (registerWord j ((2 : ℤ)^(((finProdFinEquiv (m := m) (n := b)).symm (t j).1).2.val) *
        Q484.Smooth.kernelFreq ⌊x^3/2⌋₊ k)).length ≤ K)
    (original changed : X → A) (B error : ℝ)
    (hb : 1 ≤ B) (he : 0 ≤ error)
    (ho : ∀ x, ‖original x‖ ≤ B) (hc : ∀ x, ‖changed x‖ ≤ B)
    (hd : ∀ x, ‖changed x - original x‖ ≤ error)
    (endpoint : I → A → ℂ) (L : ℝ) (hl : 0 ≤ L)
    (lip : ∀ i x y, ‖endpoint i x - endpoint i y‖ ≤ L * ‖x - y‖) :
    let w := fun j : Fin s => fun k : ℕ =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength ⌊x^3/2⌋₊ k
        (Q484.Smooth.cosineMass ⌊x^3/2⌋₊) (t j).2
    let letters := fun j : Fin s => fun k : ℕ =>
      registerWord j ((2 : ℤ)^(((finProdFinEquiv (m := m) (n := b)).symm (t j).1).2.val) *
        Q484.Smooth.kernelFreq ⌊x^3/2⌋₊ k)
    let words := Finset.range (2*⌊x^3/2⌋₊+1)
    let weight := fun p : Fin s → Option (↥words) =>
      (List.ofFn (fun j => (p j).elim (1 : ℂ) (fun k => w j k.val))).prod
    let path := fun p : Fin s → Option (↥words) =>
      (List.ofFn (fun j => (p j).elim [correction j] (fun k => letters j k.val))).flatten
    Real.sqrt (∑ i, ‖(∑ p, weight p * endpoint i ((path p).map changed).prod) -
      (∑ p, weight p * endpoint i ((path p).map original).prod)‖ ^ 2) ≤
      Real.sqrt (Fintype.card I : ℝ) * ((3 * R + 1)^s *
        ((↑(s * max 1 K) : ℝ) * (L * B ^ (s * max 1 K)) * error)) := by
  intro w letters
  exact earlyN5WeightedActual25 x R hx hR hscale w
    (fun j k _ => Q484.Smooth.cosineBitWeight_norm ⌊x^3/2⌋₊ k (t j).2)
    letters correction K bounded original changed B error hb he ho hc hd endpoint L hl lip

end Q484.Unnumbered20
