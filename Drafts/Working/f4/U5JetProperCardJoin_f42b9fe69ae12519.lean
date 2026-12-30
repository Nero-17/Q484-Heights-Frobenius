import ShiftU5ProperCoords
import ShiftU5MonomialCard
import ShiftU5FullLabelCard

namespace Q484.Sampling
open Finset
open scoped Classical

/-- The proper variables share a single degree bound. The all-empty selection
is included in their dictionary. Full registers contribute separately. -/
theorem u5JetProperCardJoin (k d L₁ N J J' m : ℕ)
    (hk : 2 ≤ k) (hN : 0 < N) (hJ : 1 ≤ J) (hJ' : 1 ≤ J')
    (S₀ : AddSubgroup (Fin (d ^ k) → ZMod N)) (hm : S₀.index = m) :
    let proper := univ.filter (fun f : Fin k → Option (Fin L₁ × Fin d) => ∃ i, f i = none)
    let p := proper.card
    let basis := (Fin (k * L₁) → ((Fin d → ZMod N) ×
        {a : Fin d → ℕ // (∑ i, a i) < J})) ×
      ((Fin p → ZMod N) × {a : Fin p → ℕ // (∑ i, a i) < J'})
    let p₀ := (1 + d * L₁)^k - (d * L₁)^k
    let H₀ := (N^d * (J - 1 + d).choose d)^(k * L₁) *
      N^p₀ * (J' - 1 + p₀).choose p₀
    p = p₀ ∧
    (fun _ : Fin k => (none : Option (Fin L₁ × Fin d))) ∈ proper ∧
    Nat.card basis = H₀ ∧
    Nat.card (basis × ((Fin k → Fin L₁) → (↥S₀ × Fin m))) =
      H₀ * N ^ (d ^ k * L₁ ^ k) := by
  intro proper p basis p₀ H₀
  obtain ⟨hp, _, hempty⟩ := shiftU5ProperCoords k d L₁ hk
  change p = p₀ at hp
  have hb : Nat.card basis = H₀ := by
    unfold basis H₀
    rw [Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fun,
      Nat.card_zmod, Nat.card_fin, shiftU5MonomialCard d J hJ,
      Nat.card_fin, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin, shiftU5MonomialCard p J' hJ', hp, mul_assoc]
  refine ⟨hp, hempty, hb, ?_⟩
  rw [Nat.card_prod, hb, (Q484.Shift.u5FullLabelCard N d k L₁ m hN S₀ hm).2]

#print axioms u5JetProperCardJoin
end Q484.Sampling
