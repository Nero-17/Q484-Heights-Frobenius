import Q484.Local.DiscReceivingRows
open CategoryTheory AlgebraicGeometry Q484.Division
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Main Filter Finset
set_option maxHeartbeats 4000000 in
theorem u8DiscSliceWitnessTower :
open CategoryTheory AlgebraicGeometry Q484.Division Q484.Readout Q484.Geometry Q484.Local Q484.Main Filter in open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} (E : VectorExtension V) {n : ℕ}
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (H : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (rows : receivingRows E ep v C.U C.coord H k m D Q label),
    ∃ c : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] {T : Type} (σ : T → D r →ₐ[K] L),
    let N := m r ^ k
    ∃ (b : T → Fin n → ZMod N) (accept : T → FullGrid (Fin n) N → Prop),
    ∃ bad : T → Fin N → Finset (Fin n → ZMod N),
      (∀ w a, (bad w a).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N)) ∧
      (accept = fun w y =>
        let x := (discShear (b w)).symm y
        ∀ j, gridLabel x j ∉ bad w x.1) ∧
      (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ w y,
        (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept w (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E (σ w) (gridBlock 0 (label r) y j))) ∧
      (∀ w x, receivingPoints E (σ w) (gridBlock (Q r) (label r) x none) =
        receivingPoints E (σ w) (gridBlock 0 (label r) (discShear (b w) x) none) +
          ep (((x.1.val : L) / N) • v)) ∧
      ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E (σ w) (gridBlock (Q r) (label r) x j)) := by
  intro K Ω L _ _ _ _ _ _ _ V E n ep v base ρ _ C H k m D Q label rows
  obtain ⟨c,hr⟩ := rows
  refine ⟨c,?_⟩
  filter_upwards [hr] with r h
  intro _ T σ N
  have one (σ : D r →ₐ[K] L) :
    ∃ (b : Fin n → ZMod N) (bad : Fin N → Finset (Fin n → ZMod N)) (accept : FullGrid (Fin n) N → Prop),
    (accept = fun y => ∀ j, gridLabel ((discShear b).symm y) j ∉ bad ((discShear b).symm y).1) ∧
    (∀ a, (bad a).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N)) ∧
      (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ y,
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ x, receivingPoints E σ (gridBlock (Q r) (label r) x none) =
        receivingPoints E σ (gridBlock 0 (label r) (discShear b x) none) +
          ep (((x.1.val : L) / N) • v)) ∧
      (∀ y, accept y → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E σ (gridBlock 0 (label r) y j))) ∧
      ∀ x, accept (discShear b x) → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E σ (gridBlock (Q r) (label r) x j)) := by
    obtain ⟨b,_,split,slices⟩ := h σ
    choose bad bound ok using fun j : Fin N => slices j.val
    let keep := fun x : FullGrid (Fin n) N => ∀ j, gridLabel x j ∉ bad x.1
    refine ⟨b,bad,fun y => keep ((discShear b).symm y),rfl,bound,?_,?_,?_,?_⟩
    · intro q hq y
      refine le_trans ?_ (translationFiber bad (2*c) q bound hq ((discShear b).symm y))
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro a ha
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have filtered {I : Type} (p : I → Prop) (d : DecidablePred p)
          (s : Finset I) (i : I) (hi : i ∈ @Finset.filter I p d s) : p i := by
        letI := d
        exact (Finset.mem_filter.mp hi).2
      have hh := @filtered _ _ _ _ a ha
      change ¬ keep ((discShear b).symm (y + gridTorsionEmbed (Fin n) N a)) at hh
      rw [discShear_translate] at hh
      exact hh
    · intro x
      change receivingPoints E σ (x.1.val • Q r + label r x.2.1) =
        receivingPoints E σ (x.1.val • (0 : fieldRows E.total (D r)) +
          label r (x.2.1 + x.1.val • b)) + _
      rw [smul_zero, zero_add]
      exact split x.1.val x.2.1
    · intro y
      obtain ⟨x,rfl⟩ := (discShear b).surjective y
      intro hkeep j
      change keep ((discShear b).symm (discShear b x)) at hkeep
      rw [Equiv.symm_apply_apply] at hkeep
      cases j with
      | none =>
        change rowBound _ _ _ _ (receivingPoints E σ (x.1.val • (0 : fieldRows E.total (D r)) +
          label r (x.2.1 + x.1.val • b)))
        rw [smul_zero, zero_add]
        exact (ok x.1 x.2.1 (hkeep none)).2.1
      | some i => exact (ok x.1 (x.2.2 i) (hkeep (some i))).1
    intro x
    intro hkeep j
    change keep ((discShear b).symm (discShear b x)) at hkeep
    rw [Equiv.symm_apply_apply] at hkeep
    cases j with
    | none => exact (ok x.1 x.2.1 (hkeep none)).2.2
    | some i => exact (ok x.1 (x.2.2 i) (hkeep (some i))).1
  choose b bad accept spec using fun w => one (σ w)
  refine ⟨b, accept, bad, fun w => (spec w).2.1, funext (fun w => (spec w).1), ?_, ?_, ?_, ?_⟩
  · exact fun q hq w => (spec w).2.2.1 q hq
  · exact fun w => (spec w).2.2.2.2.1
  · exact fun w => (spec w).2.2.2.1
  · exact fun w => (spec w).2.2.2.2.2
end Q484.Local
