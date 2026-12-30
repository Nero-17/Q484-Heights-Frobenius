import Mathlib

open scoped ENat

namespace Q484.Local

theorem n9CommonGenericCoefficient :
  ∀ {ι Y : Type} [TopologicalSpace Y] [T0Space Y] (η : Y) (D : Set Y) (hη : closure ({η} : Set Y) = D) (B : Finset ι) (incident : ι → Prop)
    [DecidablePred incident] (n l : ι → ℕ) (next : ℕ)
    (hstep : next = ∑ i ∈ B, n i * l i)
    (hn : ∀ i ∈ B, 0 < n i)
    (hoff : ∀ i ∈ B, ¬ incident i → l i = 0)
    (A : ↥(B.filter incident) → Type) [∀ i, CommRing (A i)]
    (p : ∀ i, PrimeSpectrum (A i)) (chart : ∀ i, PrimeSpectrum (A i) → Y)
    (hchart : ∀ i, closure ({chart i (p i)} : Set Y) = D)
    (a : ∀ i, A i)
    (R : ↥(B.filter incident) → Type) [∀ i, CommRing (R i)]
    (e : ∀ i, Localization.AtPrime (p i).asIdeal ≃+* R i)
    (g : ∀ i, R i) (v : ∀ i, (R i)ˣ)
    (hcoord : ∀ i, g i = (v i : R i) * e i (algebraMap (A i) (Localization.AtPrime (p i).asIdeal) (a i)))
    (hl : ∀ i : ↥(B.filter incident), l i.val = (Ring.ord (R i) (g i)).toNat)
    (hlocal : ∀ i, let O := Localization.AtPrime (p i).asIdeal
                   let L := Ring.ord O (algebraMap (A i) O (a i))
                   L ≠ ⊤ ∧ 0 < L.toNat)
    (htransport : ∀ i, let O := Localization.AtPrime (p i).asIdeal
                       Ring.ord O (algebraMap (A i) O (a i)) = Ring.ord (R i) (g i)),
    (∀ i, chart i (p i) = η) ∧
    next = (∑ i : ↥(B.filter incident), n i.val * (Ring.ord (R i) (g i)).toNat) ∧
    (0 < next ↔ ∃ i : ↥(B.filter incident), chart i (p i) = η ∧
      0 < (Ring.ord (R i) ((v i : R i) * e i (algebraMap (A i) (Localization.AtPrime (p i).asIdeal) (a i)))).toNat) := by
  intro ι Y _ _ η D hη B incident _ n l total hstep hn hoff A _ p chart hchart a R _ e g v hcoord hl hlocal htransport
  have hpoint : ∀ i, chart i (p i) = η := fun i =>
    Inseparable.eq (inseparable_iff_closure_eq.mpr ((hchart i).trans hη.symm))
  have hsum : total = ∑ i : ↥(B.filter incident), n i.val * (Ring.ord (R i) (g i)).toNat := by
    calc
      total = ∑ i ∈ B, n i * l i := hstep
      _ = ∑ i ∈ B.filter incident, n i * l i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset incident B)
        intro i hi hnot
        have hneg : ¬ incident i := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
        rw [hoff i hi hneg, mul_zero]
      _ = ∑ i : ↥(B.filter incident), n i.val * (Ring.ord (R i) (g i)).toNat := by
        rw [← Finset.sum_attach (B.filter incident) (fun i => n i * l i)]
        exact Finset.sum_congr rfl fun i _ => congrArg (n i.val * ·) (hl i)
  refine ⟨hpoint, hsum, ?_⟩
  constructor
  · intro hpos
    have hex : Nonempty ↥(B.filter incident) := by
      by_contra hempty
      letI : IsEmpty ↥(B.filter incident) := not_nonempty_iff.mp hempty
      rw [hsum] at hpos
      simp at hpos
    obtain ⟨i⟩ := hex
    refine ⟨i, hpoint i, ?_⟩
    rw [← hcoord i, ← htransport i]
    exact (hlocal i).2
  · rintro ⟨i, _, hi⟩
    rw [← hcoord i] at hi
    rw [hsum]
    exact lt_of_lt_of_le (Nat.mul_pos (hn i.val (Finset.mem_filter.mp i.property).1) hi)
      (Finset.single_le_sum
        (f := fun j : ↥(B.filter incident) => n j.val * (Ring.ord (R j) (g j)).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end Q484.Local
