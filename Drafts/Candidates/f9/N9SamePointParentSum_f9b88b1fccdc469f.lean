import N9ZeroParentContribution
import N9CartierCoefficient

theorem Q484.Local.n9SamePointParentSum : ∀ {ι Y : Type} [TopologicalSpace Y] (η : Y) (D H : Set Y)
    (hη : closure ({η} : Set Y) = D) (hcut : D ⊆ H)
    (P C : Finset ι) (V : ι → Set Y)
    (hC : ∀ i, i ∈ C ↔ i ∈ P ∧ η ∈ V i)
    (hclosed : ∀ i ∈ P, IsClosed (V i))
    (B : Finset ↥C) (hB : ∀ i : ↥C, i ∈ B ↔ D ⊆ V i.val ∩ H)
    (R : ↥C → Type) [∀ i, CommRing (R i)]
    (g : ∀ i, R i) (v : ∀ i, (R i)ˣ) (n l : ι → ℕ)
    (hn : ∀ i ∈ P, 0 < n i)
    (hoff : ∀ i ∈ P, i ∉ C → l i = 0)
    (hon : ∀ i : ↥C, l i.val = (Ring.ord (R i) (g i)).toNat)
    (hproper : ∀ i ∈ B, Ideal.span ({g i} : Set (R i)) ≠ ⊤)
    (hfinite : ∀ i ∈ B, Module.length (R i)
      (R i ⧸ Ideal.span ({g i} : Set (R i))) ≠ ⊤),
    B = C.attach ∧
    (∑ i ∈ P, n i * l i) =
      (∑ i ∈ B, n i.val * (Ring.ord (R i) ((v i : R i) * g i)).toNat) ∧
    (0 < (∑ i ∈ P, n i * l i) ↔ ∃ i ∈ P, η ∈ V i) := by
  classical
  intro ι Y _ η D H hη hcut P C V hC hclosed B hB R _ g v n l hn hoff hon hproper hfinite
  have sub : C ⊆ P := fun i hi => ((hC i).mp hi).1
  have allB : ∀ i : ↥C, i ∈ B := by
    intro i
    apply (hB i).mpr
    have hi := (hC i.val).mp i.property
    have hD : D ⊆ V i.val := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hi.2) (hclosed i.val hi.1)
    exact Set.subset_inter hD hcut
  have heq : B = C.attach := by
    ext i
    exact ⟨fun _ => Finset.mem_attach C i, fun _ => allB i⟩
  have reduce := (Q484.Local.n9ZeroParentContribution P C sub B R g n l hoff hon
    (fun i hi => False.elim (hi (allB i)))).2
  have coeff := Q484.Local.n9CartierCoefficient B R g v (fun i => n i.val)
    (fun i _ => hn i.val (sub i.property)) hproper hfinite
  refine ⟨heq, reduce.trans coeff.2.1.symm, ?_⟩
  rw [reduce, coeff.2.2]
  constructor
  · rintro ⟨i, _⟩
    exact ⟨i.val, (hC i.val).mp i.property⟩
  · rintro ⟨i, hi, hηi⟩
    exact ⟨⟨i, (hC i).mpr ⟨hi, hηi⟩⟩, allB _⟩
