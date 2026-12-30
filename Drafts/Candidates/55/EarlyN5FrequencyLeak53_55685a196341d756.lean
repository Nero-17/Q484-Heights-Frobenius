import EarlyN5FiberComplement51
import Q484.Arch.Frequency

namespace Q484.Tensor

theorem earlyN5FrequencyLeak53 {d N L R : ℕ} (jets : Finset (Fin d → ℕ))
    (label : ↥jets × (Fin d → ℕ)) :
    let X := ↥jets × (Fin d → Fin N)
    let cell := fun i : X => Q484.Arch.frequencyBox L R i
    let outside : (X → ℂ) →ₗ[ℂ] ({i : X // cell i ≠ label} → ℂ) :=
      LinearMap.pi (fun i => LinearMap.proj i.val)
    let box := LinearMap.ker outside
    ∀ U V G E D P : Matrix X X ℂ,
      U * (G - E) * V = D + P →
      (∀ x y, cell x ≠ cell y → D x y = 0) →
      P.rank * R^40 ≤ (2*d+1) * Fintype.card X →
      Module.finrank ℂ ((X → ℂ) ⧸ box) = Fintype.card {i : X // cell i ≠ label} ∧
      (∀ x ∈ box, D.mulVecLin x ∈ box) ∧
      outside.comp ((U * (G - E) * V).mulVecLin.comp box.subtype) =
        outside.comp (P.mulVecLin.comp box.subtype) ∧
      Module.finrank ℂ (LinearMap.range
        (outside.comp ((U * (G - E) * V).mulVecLin.comp box.subtype))) * R^40 ≤
        (2*d+1) * Fintype.card X := by
  intro X cell outside box U V G E D P h hD hP
  have hbox : ∀ x, x ∈ box ↔ ∀ i, cell i ≠ label → x i = 0 := by
    intro x
    change outside x = 0 ↔ _
    constructor
    · intro hx i hi
      exact congrFun hx ⟨i, hi⟩
    · intro hx
      funext i
      exact hx i.val i.property
  have stable : ∀ x ∈ box, D.mulVecLin x ∈ box := by
    intro x hx
    refine (hbox _).mpr ?_
    intro i hi
    change (∑ j, D i j * x j) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : cell j = label
    · rw [hD i j (fun he => hi (he.trans hj)), zero_mul]
    · rw [(hbox x).mp hx j hj, mul_zero]
  have leak : outside.comp ((U * (G - E) * V).mulVecLin.comp box.subtype) =
      outside.comp (P.mulVecLin.comp box.subtype) := by
    rw [h, Matrix.mulVecLin_add]
    apply LinearMap.ext
    intro x
    have hz : outside (D.mulVecLin x.val) = 0 := stable x.val x.property
    change outside (D.mulVecLin x.val + P.mulVecLin x.val) = outside (P.mulVecLin x.val)
    rw [map_add, hz, zero_add]
  refine ⟨earlyN5FiberComplement51 cell label box hbox, stable, leak, ?_⟩
  rw [leak]
  have sub : LinearMap.range (outside.comp (P.mulVecLin.comp box.subtype)) ≤
      (LinearMap.range P.mulVecLin).map outside := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x.val, rfl⟩, rfl⟩
  have hr : Module.finrank ℂ (LinearMap.range (outside.comp (P.mulVecLin.comp box.subtype))) ≤
      P.rank := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  exact (Nat.mul_le_mul_right _ hr).trans hP

end Q484.Tensor
