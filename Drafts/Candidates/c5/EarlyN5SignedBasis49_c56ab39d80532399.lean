import EarlyN5SignedGridLift47
import EarlyN5BasisDefect48

namespace Q484.Unnumbered20

theorem earlyN5SignedBasis49
    (loss : ∀ {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (origin : W → I → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (i : I) (u : ℤ) (R : ℝ) (hR : 1 ≤ R)
    (frequency : 4 * |(u : ℝ)| * R^19 ≤ (N : ℝ)),
    let f : I → ℤ := fun j => if j = i then u else 0
    4 * R^19 * ((Q484.Corners.globalMatrix N origin (-f) 1 -
      Q484.Smooth.blockShiftLetter N W f).rank : ℝ) ≤
      (Fintype.card (W × (I → Fin N)) : ℝ))
    {T Y W X : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] [Fintype X]
    (N k s n : ℕ) [NeZero N] (R : ℝ) (hR : 1 ≤ R)
    (hn : 2 * (n : ℝ) ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (origin : W → Fin k → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (e : (T × Y × W × (Fin k → Fin N)) ≃ X)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [DecidableEq X]
    (basis : Module.Basis X ℂ V) (box : Submodule ℂ V) :
    (s = 0 → ¬ ∃ r : ℕ, r < s) ∧
    ∀ r : ℕ, r < s → ∀ z : ℤ, -(n : ℤ) ≤ z → z ≤ n → ∀ i : Fin k,
      let f : Fin k → ℤ := fun j => if j = i then (2 : ℤ)^r * z else 0
      let A := Q484.Compression.registerShift T (Q484.Compression.registerShift Y
        (Q484.Corners.globalMatrix N origin (-f) 1))
      let B := Q484.Compression.registerShift T (Q484.Compression.registerShift Y
        (Q484.Smooth.blockShiftLetter N W f))
      ∀ (P Q : Module.End ℂ V) (p q : Module.End ℂ box),
        (∀ a b, basis.repr (P (basis (e b))) (e a) = A a b) →
        (∀ a b, basis.repr (Q (basis (e b))) (e a) = B a b) →
        (∀ x : box, box.subtype (p x) = P (box.subtype x)) →
        (∀ x : box, box.subtype (q x) = Q (box.subtype x)) →
        (LinearMap.toMatrix basis basis P - LinearMap.toMatrix basis basis Q).rank =
          ((A - B).reindex e e).rank ∧
        ((LinearMap.toMatrix basis basis P - LinearMap.toMatrix basis basis Q).rank : ℝ) ≤
          (1 / R^18) * (Fintype.card X : ℝ) ∧
        (Module.finrank ℂ (LinearMap.range (p - q)) : ℝ) ≤
          (1 / R^18) * (Fintype.card X : ℝ) := by
  have lifted := earlyN5SignedGridLift47 loss N k s n R hR hn hs origin disjoint e
  refine ⟨lifted.1, ?_⟩
  intro r hr z hlo hhi i f A B P Q p q left right hp hq
  have transfer := earlyN5BasisDefect48 e basis box A B P Q p q left right hp hq
  have eq := transfer.1
  rw [map_sub] at eq
  rw [eq]
  refine ⟨rfl, ?_⟩
  have bound : 4 * R^19 * (((A - B).reindex e e).rank : ℝ) ≤
      (Fintype.card X : ℝ) := ((lifted.2 r hr z hlo hhi).2 i).2
  have scale : R^18 ≤ 4 * R^19 := by
    rw [pow_succ R 18, ← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have cost : (((A - B).reindex e e).rank : ℝ) ≤ (1 / R^18) * (Fintype.card X : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right scale (by positivity)).trans bound
  exact ⟨cost, ((Nat.cast_le (α := ℝ)).mpr transfer.2.2).trans cost⟩

end Q484.Unnumbered20
