import ShiftU5FullLabelCard
import ShiftU5MonomialCard
import ShiftU5ProperCoords
import ShiftU5Registers

namespace Q484.Sampling
open scoped Classical

private theorem u5CoordMonomialCard (ι : Type) [Fintype ι] (J : ℕ) (hJ : 1 ≤ J) :
    Nat.card {a : ι → ℕ // (∑ i, a i) < J} =
      (J - 1 + Fintype.card ι).choose (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  let reindex : {a : ι → ℕ // (∑ i, a i) < J} ≃
      {a : Fin (Fintype.card ι) → ℕ // (∑ i, a i) < J} :=
    { toFun := fun a => ⟨fun i => a.val (e.symm i), by
        rw [Equiv.sum_comp e.symm a.val]
        exact a.property⟩
      invFun := fun a => ⟨fun i => a.val (e i), by
        rw [Equiv.sum_comp e a.val]
        exact a.property⟩
      left_inv := by intro a; apply Subtype.ext; funext i; simp
      right_inv := by intro a; apply Subtype.ext; funext i; simp }
  exact (Nat.card_congr reindex).trans (shiftU5MonomialCard _ J hJ)

theorem u5ActualBasisJoin (N d k L m J J' : ℕ) (hN : 0 < N)
    (hk : 2 ≤ k) (hJ : 1 ≤ J) (hJ' : 1 ≤ J')
    (S : AddSubgroup (Fin (d ^ k) → ZMod N)) (hm : S.index = m) :
    let P := Finset.univ.filter (fun f : Fin k → Option (Fin L × Fin d) => ∃ i, f i = none)
    let p := (1 + d * L)^k - (d * L)^k
    (fun _ : Fin k => (none : Option (Fin L × Fin d))) ∈ P ∧
    Nat.card (((Fin k × Fin L) → ((Fin d → ZMod N) ×
      {a : Fin d → ℕ // (∑ i, a i) < J})) ×
      ((↥P → ZMod N) × {a : ↥P → ℕ // (∑ i, a i) < J'}) ×
      ((Fin k → Fin L) → (↥S × Fin m))) =
      ((N^d * (J-1+d).choose d)^(k*L) * N^p * (J'-1+p).choose p) *
        N^(d^k * L^k) := by
  intro P p
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hc, _, he⟩ := shiftU5ProperCoords k d L hk
  have hp : Fintype.card ↥P = p := (Fintype.card_coe P).trans hc
  have hz : Nat.card (ZMod N) = N := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hf := Q484.Shift.u5FullLabelCard N d k L m hN S hm
  refine ⟨he, ?_⟩
  rw [Nat.card_prod, Nat.card_prod, hf.2, Nat.card_fun, Nat.card_prod,
    Nat.card_fun, hz, Nat.card_fin, shiftU5MonomialCard d J hJ,
    Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_prod,
    Nat.card_fun, hz, Nat.card_eq_fintype_card (α := ↥P),
    u5CoordMonomialCard ↥P J' hJ', hp]
  rw [← shiftU5Registers _ m (Nat.card S) N (d^k) L k hf.1, hf.1, pow_mul]
  simp only [mul_assoc]
end Q484.Sampling
