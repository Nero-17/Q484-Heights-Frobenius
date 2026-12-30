import Mathlib

open scoped ENat

namespace Q484.Local

theorem n9CartierCoefficient :
  ∀ {ι : Type} (B : Finset ι) (R : ι → Type) [∀ i, CommRing (R i)]
    (g : ∀ i, R i) (v : ∀ i, (R i)ˣ) (n : ι → ℕ)
    (hn : ∀ i ∈ B, 0 < n i)
    (hproper : ∀ i ∈ B, Ideal.span ({g i} : Set (R i)) ≠ ⊤)
    (hfinite : ∀ i ∈ B, Module.length (R i)
      (R i ⧸ Ideal.span ({g i} : Set (R i))) ≠ ⊤),
    (∀ i ∈ B, 0 < (Ring.ord (R i) (g i)).toNat ∧
      ((Ring.ord (R i) (g i)).toNat : ℕ∞) = Ring.ord (R i) (g i)) ∧
    (∑ i ∈ B, n i * (Ring.ord (R i) ((v i : R i) * g i)).toNat) =
      (∑ i ∈ B, n i * (Ring.ord (R i) (g i)).toNat) ∧
    (0 < (∑ i ∈ B, n i * (Ring.ord (R i) (g i)).toNat) ↔ B.Nonempty) := by
  intro ι B R _ g v n hn hproper hfinite
  have hcoeff : ∀ i ∈ B, 0 < (Ring.ord (R i) (g i)).toNat ∧
      ((Ring.ord (R i) (g i)).toNat : ℕ∞) = Ring.ord (R i) (g i) := by
    intro i hi
    have hnt : Nontrivial (R i ⧸ Ideal.span ({g i} : Set (R i))) :=
      Ideal.Quotient.nontrivial_iff.mpr (hproper i hi)
    have hp : 0 < Ring.ord (R i) (g i) := Module.length_pos_iff.mpr hnt
    exact ⟨ENat.toNat_pos (ne_of_gt hp) (hfinite i hi),
      ENat.natCast_toNat (hfinite i hi)⟩
  refine ⟨hcoeff, Finset.sum_congr rfl ?_, ?_⟩
  · intro i _
    rw [Ring.ord_mul_of_isUnit_left (v i).isUnit]
  · constructor
    · intro h
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at h
      exact (lt_irrefl _) h
    · rintro ⟨i, hi⟩
      exact lt_of_lt_of_le (Nat.mul_pos (hn i hi) (hcoeff i hi).1)
        (Finset.single_le_sum (f := fun j => n j * (Ring.ord (R j) (g j)).toNat)
          (fun _ _ => Nat.zero_le _) hi)

end Q484.Local
