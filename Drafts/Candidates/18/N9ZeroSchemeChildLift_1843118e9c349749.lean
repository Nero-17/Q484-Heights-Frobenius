import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem Q484.Local.n9ZeroSchemeChildLift :
    ∀ {Z R B : Scheme.{0}} (t : Z ⟶ R) (j : R ⟶ B)
      [IsClosedImmersion t] [IsClosedImmersion j]
      (p : B) (cut : Set B) (C : Finset B)
      (hj : Set.range j = closure ({p} : Set B))
      (ht : Set.range t = Set.preimage j cut),
      let T := closure ({p} : Set B) ∩ cut
      (∀ q : B, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥T,
        closure ({q} : Set B) = Set.image (Subtype.val : ↥T → B) D) →
      ∀ (x : ↥C → R), (∀ q : ↥C, j (x q) = q.val) →
      Set.range (fun z : Z => j (t z)) = T ∧
      ∃ z : ↥C → Z, Function.Injective z ∧
        (∀ q : ↥C, t (z q) = x q) ∧
        (∀ q : ↥C, j (t (z q)) = q.val) ∧
        (∀ q : ↥C, ∀ w : Z, j (t w) = q.val ↔ w = z q) := by
  intro Z R B t j _ _ p cut C hj ht T hC x hx
  have hr : Set.range (fun z : Z => j (t z)) = T := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨hj ▸ (show j (t w) ∈ Set.range j from ⟨t w, rfl⟩),
        show t w ∈ Set.preimage j cut from ht ▸
          (show t w ∈ Set.range t from ⟨w, rfl⟩)⟩
    · intro hy
      have h : y ∈ Set.range j := hj.symm ▸ hy.1
      obtain ⟨v, rfl⟩ := h
      have hv : v ∈ Set.range t := ht.symm ▸
        (show v ∈ Set.preimage j cut from hy.2)
      obtain ⟨w, hw⟩ := hv
      exact ⟨w, congrArg (fun u : R => j u) hw⟩
  have lift : ∀ q : ↥C, ∃ w : Z, j (t w) = q.val := by
    intro q
    obtain ⟨D, _, hD⟩ := (hC q.val).mp q.property
    have hq : q.val ∈ closure ({q.val} : Set B) := subset_closure (Set.mem_singleton _)
    rw [hD] at hq
    obtain ⟨y, _, hy⟩ := hq
    have hT : q.val ∈ T := hy ▸ y.property
    exact (show q.val ∈ Set.range (fun z : Z => j (t z)) from hr.symm ▸ hT)
  choose z hz using lift
  refine ⟨hr, z, ?_, ?_, hz, ?_⟩
  · intro q r he
    apply Subtype.ext
    exact (hz q).symm.trans ((congrArg (fun w : Z => j (t w)) he).trans (hz r))
  · intro q
    exact j.isClosedEmbedding.injective ((hz q).trans (hx q).symm)
  · intro q w
    constructor
    · intro hw
      exact t.isClosedEmbedding.injective (j.isClosedEmbedding.injective (hw.trans (hz q).symm))
    · rintro rfl
      exact hz q
