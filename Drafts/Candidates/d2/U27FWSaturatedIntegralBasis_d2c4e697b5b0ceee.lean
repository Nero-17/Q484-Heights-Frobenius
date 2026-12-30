import Q484.MovingCompare.Spaces
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.Module

open Q484.MovingCompare

theorem Q484.Tensor.u27FWSaturatedIntegralBasis :
    (∀ (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ)), 0 < Module.finrank ℚ W →
      Module.finrank ℤ (lattice W) = Module.finrank ℚ W ∧
      Nonempty (Module.Basis (Fin (Module.finrank ℚ W)) ℤ (lattice W))) := by
  classical
  intro W _hpos
  let f : lattice W →ₗ[ℤ] W :=
    { toFun := fun x => ⟨fun i => (x.val i : ℚ), x.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        change ((x.val i + y.val i : ℤ) : ℚ) = (x.val i : ℚ) + (y.val i : ℚ)
        exact Int.cast_add _ _
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext i
        change ((c • x.val i : ℤ) : ℚ) = c • (x.val i : ℚ)
        simp [zsmul_eq_mul] }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    exact Int.cast_injective (α := ℚ) (congrFun (congrArg Subtype.val h) i)
  let b := Module.finBasis ℤ (lattice W)
  have hi : LinearIndependent ℚ (f ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf))
  let V := Submodule.span ℚ (Set.range (f ∘ b))
  have hmem (y : lattice W) : f y ∈ V := by
    have hy := congrArg f (b.sum_repr y)
    rw [map_sum] at hy
    rw [← hy]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact V.toAddSubgroup.zsmul_mem
      (show f (b j) ∈ V from Submodule.subset_span (Set.mem_range_self j)) _
  have hs : ⊤ ≤ V := by
    intro x _
    let d : ℤ := ∏ i, ((x.val i).den : ℤ)
    have hd : 0 < d := Finset.prod_pos fun i _ => by exact_mod_cast (x.val i).den_pos
    have div (j : Fin 3 × Fin 3) : ((x.val j).den : ℤ) ∣ d :=
      Finset.dvd_prod_of_mem (fun i => ((x.val i).den : ℤ)) (Finset.mem_univ j)
    choose t ht using div
    let z := fun i => (x.val i).num * t i
    have hz : (fun i => (z i : ℚ)) = (d : ℚ) • x.val := by
      funext i
      change (z i : ℚ) = (d : ℚ) * x.val i
      simp only [z, ht i, Int.cast_mul, Int.cast_natCast]
      rw [show ((x.val i).den : ℚ) * t i * x.val i =
        x.val i * (x.val i).den * t i by ring, Rat.mul_den_eq_num]
    have hl : z ∈ lattice W := by
      change (fun i => (z i : ℚ)) ∈ W
      rw [hz]
      exact W.smul_mem _ x.property
    have he : f ⟨z, hl⟩ = (d : ℚ) • x := Subtype.ext hz
    have hx := hmem ⟨z, hl⟩
    rw [he] at hx
    have hn : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [← inv_smul_smul₀ hn x]
    exact V.smul_mem _ hx
  have hr : Module.finrank ℤ (lattice W) = Module.finrank ℚ W := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hi hs), Fintype.card_fin]
  exact ⟨hr, ⟨Module.finBasisOfFinrankEq ℤ (lattice W) hr⟩⟩
