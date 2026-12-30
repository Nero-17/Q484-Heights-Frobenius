import Q484.MixedFull.MarkGrid
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 3000000
theorem u8MarkGridPolePullbackCard : (open scoped Classical in
∀ {R D V : Type} [Fintype R] [Fintype D] {n N : ℕ} [NeZero N]
    (e : Q484.Readout.FullGrid (Fin n) N ≃ R × D)
    (b : V → Fin n → ZMod N)
    (bad : V → Finset (Fin n → ZMod N)) (c : ℕ)
    (hbad : ∀ v, (bad v).card * N^2 ≤ c * Fintype.card (Fin n → ZMod N)),
    let π := fun v => (Q484.Mixed.markGrid (b v)).toEquiv
    let raw := fun v => (Finset.univ : Finset (Q484.Readout.FullGrid (Fin n) N)).filter
      (fun z => z.2.1 ∈ bad v ∨ ∃ j, z.2.2 j ∈ bad v)
    let pole := fun v => (raw v).image (π v).symm
    ∀ v, (∀ i, i ∈ pole v ↔ i.2.1 + i.1.val • b v ∈ bad v ∨ ∃ j, i.2.2 j ∈ bad v) ∧
      (pole v).card = (raw v).card ∧
      (pole v).card * N^2 ≤ ((n + 1) * c) * Fintype.card (R × D)) := by
  intro R D V _ _ n N _ e b bad c hbad π raw pole v
  classical
  have hcard : (pole v).card = (raw v).card :=
    Finset.card_image_of_injective _ (π v).symm.injective
  refine ⟨?_, hcard, ?_⟩
  · intro i
    have h : i ∈ pole v ↔ π v i ∈ raw v := by
      constructor
      · intro hi
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
        rw [Equiv.apply_symm_apply]
        exact hz
      · intro hi
        exact Finset.mem_image.mpr ⟨π v i, hi, (π v).symm_apply_apply i⟩
    rw [h, Finset.mem_filter]
    have hm : π v i = (i.1, i.2.1 + i.1.val • b v, i.2.2) :=
      Q484.Mixed.markGrid_apply (b v) i
    rw [hm]
    exact and_iff_right (Finset.mem_univ _)
  · let A := Fin n → ZMod N
    let cover : (Option (Fin n) × Fin N × ↥(bad v) × (Fin n → A)) →
        Q484.Readout.FullGrid (Fin n) N := fun z =>
      match z.1 with
      | none => (z.2.1, z.2.2.1.val, z.2.2.2)
      | some j => (z.2.1, z.2.2.2 j, Function.update z.2.2.2 j z.2.2.1.val)
    have sub : raw v ⊆ Finset.univ.image cover := by
      rintro ⟨a, u, w⟩ hz
      rcases (Finset.mem_filter.mp hz).2 with hu | ⟨j,hj⟩
      · exact Finset.mem_image.mpr ⟨(none, a, ⟨u,hu⟩, w), Finset.mem_univ _, rfl⟩
      · refine Finset.mem_image.mpr ⟨(some j, a, ⟨w j,hj⟩, Function.update w j u),
          Finset.mem_univ _, ?_⟩
        simp [cover, Function.update_idem]
    have hsize : (raw v).card ≤
        (n+1) * (N * ((bad v).card * Fintype.card (Fin n → A))) := by
      refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
        Fintype.card_coe, le_refl]
    rw [hcard, ← Fintype.card_congr e]
    change (raw v).card * N^2 ≤ ((n+1)*c) * Fintype.card (Fin N × A × (Fin n → A))
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ (n+1) * (N * ((bad v).card * Fintype.card (Fin n → A))) * N^2 :=
        Nat.mul_le_mul_right _ hsize
      _ = (n+1) * N * Fintype.card (Fin n → A) * ((bad v).card * N^2) := by ring
      _ ≤ (n+1) * N * Fintype.card (Fin n → A) * (c * Fintype.card A) :=
        Nat.mul_le_mul_left _ (hbad v)
      _ = _ := by ring
end Q484.Local
