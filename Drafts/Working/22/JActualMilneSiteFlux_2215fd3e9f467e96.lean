import JActualMilneSitePrice
import JActualMilneNetwork
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor MeasureTheory Q484.Unnumbered20
open scoped Classical
set_option maxHeartbeats 1600000

def milneSiteSample (S W : Finset (ℝ × ℝ)) (N h : ℕ)
    (rate M C flux : ℝ) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (site : I → ↥S)
    (D : I → Type) (_fd : ∀ j, Fintype (D j))
    (A : Bool × ℝ → Type) (_fa : ∀ d, Fintype (A d)) (leg : ∀ d, A d → I),
    (∀ j, 0 < Fintype.card (D j)) ∧
    (∑ j, log (Fintype.card (D j)) / log 2) ≤ C * N ∧
    (∀ d, Function.Injective (leg d)) ∧
    (∀ d e, (∀ v ∈ W, direction d v ≠ 0) → (∀ v ∈ W, direction e v ≠ 0) →
      (∀ v ∈ W, direction d v < 0 ↔ direction e v < 0) →
      Set.range (leg d) = Set.range (leg e)) ∧
    0 ≤ M ∧
    (∃ Y V : (∀ j, D j) → ℂ, Y ≠ 0 ∧
      (∀ w, Y w = 0 ∨ Y w = 1 ∨ Y w = -1) ∧
      (∀ d, (∀ v ∈ W, direction d v ≠ 0) →
        Function.Bijective (fun w : {w // Y w ≠ 0} => fun a : A d => w.val (leg d a))) ∧
      (∃ B E : (∀ j, D j) → ℂ,
        (∀ w, Y w = V w + B w + E w) ∧
        (∀ w, ∃ p : ℤ, B w = (2:ℂ)^⌈rate * N⌉₊ * (p:ℂ)) ∧
        (∀ w, ‖E w‖ ≤ (2:ℝ)^(-(rate*N))) ∧
        (∀ w, ∃ a : ℤ, (2:ℂ)^h * E w = (a:ℂ))) ∧
      ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
        f.cost I (Subtype.val ∘ site) D V ≤ M) ∧
    flux = ∫ d, ∑ a : A d, direction d (site (leg d a)).val *
      (log (Fintype.card (D (leg d a))) / log 2) ∂directionMeasure

