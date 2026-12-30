import JMapN22ResidueSection
import JMapN22ReductionKernel
import JMapN22CompletionResidueFinite
import JMapN22CompletionInputs
import Mathlib.Algebra.CharP.Quotient

theorem Q484.n22CompletionSectionDirect :
    ∀ (F : Type*) [Field F] [NumberField F]
      (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
      (p : ℕ) [Fact p.Prime] (_ : (p : NumberField.RingOfIntegers F) ∈ v.asIdeal),
      let O := ↥(v.adicCompletionIntegers F)
      ∃ (e : ℕ) (hle : Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O),
        0 < e ∧ Ideal.span {(p : O)} = IsLocalRing.maximalIdeal O ^ e ∧
        let ρ : (O ⧸ Ideal.span {(p : O)}) →+* IsLocalRing.ResidueField O := Ideal.Quotient.factor hle
        Function.Surjective ρ ∧ (RingHom.ker ρ) ^ e = ⊥ ∧
        ∃! σ : IsLocalRing.ResidueField O →+* (O ⧸ Ideal.span {(p : O)}),
          ρ.comp σ = RingHom.id (IsLocalRing.ResidueField O) ∧
          ∀ h : ℕ, e ≤ h → ∀ x : O ⧸ Ideal.span {(p : O)},
            x ^ (Nat.card (IsLocalRing.ResidueField O) ^ h) = σ (ρ x) := by
  intro F _ _ v p hp hmem O
  have inputs := Q484.n22CompletionInputs (NumberField.RingOfIntegers F) F v p hmem
  letI : CharZero O := inputs.1
  letI : CharP (IsLocalRing.ResidueField O) p := inputs.2
  letI : Finite (IsLocalRing.ResidueField O) := Q484.n22CompletionResidueFinite F v
  have hm : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero (IsLocalRing.ResidueField O) p
  have hle : Ideal.span {(p : O)} ≤ IsLocalRing.maximalIdeal O :=
    (Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal O)).mpr hm
  have hn : Ideal.span {(p : O)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hn hπ
  have heq : Ideal.span {(p : O)} = IsLocalRing.maximalIdeal O ^ e := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact he
  have hpos : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro hz
    have ht := hle
    rw [heq, hz, pow_zero, Ideal.one_eq_top] at ht
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (top_unique ht)
  letI : CharP (O ⧸ Ideal.span {(p : O)}) p := CharP.quotient O p hm
  let ρ : (O ⧸ Ideal.span {(p : O)}) →+* IsLocalRing.ResidueField O := Ideal.Quotient.factor hle
  have hk := Q484.n22ReductionKernel O (Ideal.span {(p : O)}) (IsLocalRing.maximalIdeal O)
    hle e heq.symm.le
  exact ⟨e, hle, hpos, heq, hk.1, hk.2, Q484.n22ResidueSection
    (O ⧸ Ideal.span {(p : O)}) (IsLocalRing.ResidueField O) p ρ hk.1 e hk.2⟩
