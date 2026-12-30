import Mathlib

theorem Q484.Local.n9ZeroParentContribution : ∀ {ι : Type} (P C : Finset ι) (hC : C ⊆ P)
    (B : Finset ↥C) (R : ↥C → Type) [∀ i, CommRing (R i)]
    (g : ∀ i, R i) (n l : ι → ℕ)
    (hoff : ∀ i ∈ P, i ∉ C → l i = 0)
    (hon : ∀ i : ↥C, l i.val = (Ring.ord (R i) (g i)).toNat)
    (hunit : ∀ i : ↥C, i ∉ B → IsUnit (g i)),
    (∀ i : ↥C, i ∉ B →
      Ideal.span ({g i} : Set (R i)) = ⊤ ∧
      Module.length (R i) (R i ⧸ Ideal.span ({g i} : Set (R i))) = 0 ∧
      l i.val = 0) ∧
    (∑ i ∈ P, n i * l i) =
      ∑ i ∈ B, n i.val * (Ring.ord (R i) (g i)).toNat := by
  classical
  intro ι P C hC B R _ g n l hoff hon hunit
  have zeroTerm : ∀ i : ↥C, i ∉ B →
      Ideal.span ({g i} : Set (R i)) = ⊤ ∧
      Module.length (R i) (R i ⧸ Ideal.span ({g i} : Set (R i))) = 0 ∧
      l i.val = 0 := by
    intro i hi
    have htop := Ideal.span_singleton_eq_top.mpr (hunit i hi)
    have hz : Module.length (R i) (R i ⧸ Ideal.span ({g i} : Set (R i))) = 0 := by
      apply Module.length_eq_zero_iff.mpr
      constructor
      intro x y
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      rw [htop]
      exact Submodule.mem_top
    exact ⟨htop, hz, by rw [hon i, Ring.ord, hz]; rfl⟩
  refine ⟨zeroTerm, ?_⟩
  calc
    _ = ∑ i ∈ C, n i * l i := by
      symm
      apply Finset.sum_subset hC
      intro i hi hn
      rw [hoff i hi hn, mul_zero]
    _ = ∑ i ∈ C.attach, n i.val * l i.val :=
      (Finset.sum_attach C (fun i => n i * l i)).symm
    _ = ∑ i ∈ B, n i.val * l i.val := by
      symm
      apply Finset.sum_subset (show B ⊆ C.attach from fun i _ => Finset.mem_attach C i)
      intro i _ hi
      rw [(zeroTerm i hi).2.2, mul_zero]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [hon i]
