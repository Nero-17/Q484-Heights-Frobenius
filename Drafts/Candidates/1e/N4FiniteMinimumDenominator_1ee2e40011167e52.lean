import Q484.Local.EnvelopeIdeal
import Q484.Local.RegisterCost
import Q484.Readout.ChartDenExists
import Q484.Readout.RowFiniteIdeal
open NumberField Q484.Smooth
open Q484.Local
set_option maxHeartbeats 2000000 in
theorem Q484.Local.n4FiniteMinimumDenominator :
∀ {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y] (M : Matrix X Y K),
  ∃ D : Ideal (NumberField.RingOfIntegers K), D ≠ ⊥ ∧
    (∀ J : Ideal (NumberField.RingOfIntegers K), J ≤ D ↔ ∀ i j, IdealClears J (M i j)) ∧
    IsLeast {H : ℝ | ∃ f : NumberField.FinitePlace K → ℝ,
      (∀ v, 0 ≤ f v) ∧
      (∀ (v : NumberField.FinitePlace K) i j, v (M i j) ≤ Real.exp (f v)) ∧
      ∀ s : Finset (NumberField.FinitePlace K),
        (∑ v ∈ s, f v / (Module.finrank ℚ K : ℝ)) ≤ H}
      (normalizedLogNorm D) := by
  intro K X Y _ _ _ _ M
  let D : Ideal (RingOfIntegers K) := {
    carrier := {a | ∀ i j, ∃ b : RingOfIntegers K,
      algebraMap (RingOfIntegers K) K a * M i j = algebraMap (RingOfIntegers K) K b}
    zero_mem' := by
      intro i j
      exact ⟨0, by simp⟩
    add_mem' := by
      intro a b ha hb i j
      obtain ⟨u, hu⟩ := ha i j
      obtain ⟨v, hv⟩ := hb i j
      exact ⟨u + v, by rw [map_add, add_mul, hu, hv, map_add]⟩
    smul_mem' := by
      intro a b hb i j
      obtain ⟨v, hv⟩ := hb i j
      exact ⟨a * v, by rw [smul_eq_mul, map_mul, mul_assoc, hv, map_mul]⟩ }
  have spec (J : Ideal (RingOfIntegers K)) : J ≤ D ↔ ∀ i j, IdealClears J (M i j) := by
    constructor
    · intro h i j a ha
      exact (show ∀ i j, ∃ b : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K a * M i j = algebraMap (RingOfIntegers K) K b from h ha) i j
    · intro h a ha i j
      exact h i j a ha
  obtain ⟨J,hJ,hclear⟩ := Q484.Readout.finiteIdealClears (fun z : X × Y => M z.1 z.2)
  have hD : D ≠ ⊥ := by
    have hjd := (spec J).mpr (fun i j => hclear (i,j))
    exact fun he => hJ (bot_unique (he ▸ hjd))
  refine ⟨D,hD,spec,?_,?_⟩
  · obtain ⟨f,hf,hentry,hcost⟩ := registerFiniteCost D hD (fun _ => 0)
    refine ⟨f,hf,fun v i j => hentry v D (fun _ h => h) _ ((spec D).mp le_rfl i j),?_⟩
    intro s
    simpa [coefficientCost] using hcost s
  · rintro H ⟨f,hf,hentry,hcost⟩
    obtain ⟨E,hE,hbudget,hclearE⟩ := Q484.Readout.rowFiniteIdeal f (fun _ => 0)
      hf (fun _ => le_rfl) (H := H) (fun s => by simpa [coefficientCost] using hcost s)
    have hed := (spec E).mpr (fun i j => hclearE _ (fun v => hentry v i j))
    have hn : Ideal.absNorm D ≤ Ideal.absNorm E :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hE))
        (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hed))
    have hd : 0 < (Ideal.absNorm D : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD)
    exact le_trans (div_le_div_of_nonneg_right (Real.log_le_log hd (Nat.cast_le.mpr hn))
      (Nat.cast_nonneg (Module.finrank ℚ K))) hbudget
