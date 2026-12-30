import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Defs

namespace Q484

theorem n22DVRExponent (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField O) p] :
    ∃ e : ℕ, 0 < e ∧ Ideal.span {(p : O)} = IsLocalRing.maximalIdeal O ^ e ∧
      Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O := by
  have hle : Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O := by
    apply (Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal O)).mpr
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero (IsLocalRing.ResidueField O) p
  have hn : Ideal.span {(p : O)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hn hπ
  have heq : Ideal.span {(p : O)} = IsLocalRing.maximalIdeal O ^ e := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact he
  refine ⟨e, Nat.pos_of_ne_zero ?_, heq, hle⟩
  intro hz
  rw [heq, hz, pow_zero, Ideal.one_eq_top] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (top_unique hle)

end Q484
