import JV10Translate1720
import Q484Recovery091
open Finset Q484.Division Q484.Readout Q484.Criterion
open scoped Classical Fin.CommRing
namespace Q484.Main

theorem recovery095 {n N : ℕ} [NeZero N] {G : Type} [AddCommGroup G]
    (Q : G) (label : (Fin n → ZMod N) →+ G)
    (b : Fin n → ZMod N) (q : ℕ)
    (accept : FullGrid (Fin n) N → Prop) (chart : Option (Fin n) → G → Prop)
    (ha : ∀ x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (x : FullGrid (Fin n) N) :
    let projected := fun y => ∀ j, chart j (gridBlock Q label y j)
    let both := fun y => accept y ∧ projected (discShear b y)
    (∀ a j, gridBlock Q label (discShear b (x + gridTorsionEmbed (Fin n) N a)) j =
      gridBlock Q label (discShear b x) j + label (a j)) ∧
    (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
    Fintype.card (Option (Fin n) → Fin n → ZMod N) +
      (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ ∀ j, chart j (gridBlock Q label (discShear b x) j + label (a j))).card * q := by
  intro projected both
  constructor
  · intro a j
    rw [shearTranslate1720, gridBlock_translate]
  · have h := translatedShearBudget1720 b q accept projected both ha
      (fun _ h₁ h₂ => ⟨h₁,h₂⟩) x
    simpa only [projected, gridBlock_translate] using h
#print axioms recovery095
end Q484.Main
