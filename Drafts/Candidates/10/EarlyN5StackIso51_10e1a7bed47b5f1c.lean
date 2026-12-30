import Mathlib
import Q484.Smooth.JetLayers

namespace Q484.Tensor
open Q484.Smooth
open scoped Classical

theorem earlyN5StackIso51 {E F T I₁ I₂ : Type}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Fintype F]
    (d J L k m : ℕ) (box : Submodule ℂ E) (direction : T)
    (differential : T →ₗ[ℂ] (E →ₗ[ℂ] (F × ↥(jetIndices d J) → ℂ)))
    (left : I₁ → F × ↥(jetIndices d J)) (right : I₂ → F × ↥(jetIndices d J))
    (hl : ∀ i, (left i).2.val ∈ jetIndices d (J-L^k*m))
    (hr : ∀ i, (right i).2.val ∈ jetIndices d (J-L^k*m))
    (cover : ∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      (∃ i, left i = z) ∨ (∃ i, right i = z)) :
    let tensor := (differential direction).comp box.subtype
    let allRows := LinearMap.pi (fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} =>
      (LinearMap.proj z.val : (F × ↥(jetIndices d J) → ℂ) →ₗ[ℂ] ℂ).comp tensor)
    let stack : box →ₗ[ℂ] ((I₁ → ℂ) × (I₂ → ℂ)) :=
      (LinearMap.pi (fun i =>
        (LinearMap.proj (left i) : (F × ↥(jetIndices d J) → ℂ) →ₗ[ℂ] ℂ).comp tensor)).prod
      (LinearMap.pi (fun i =>
        (LinearMap.proj (right i) : (F × ↥(jetIndices d J) → ℂ) →ₗ[ℂ] ℂ).comp tensor))
    let S := LinearMap.ker allRows
    LinearMap.ker stack = S ∧
    ∃ iso : (box ⧸ S) ≃ₗ[ℂ] LinearMap.range stack,
      (∀ x : box, (iso (S.mkQ x)).val =
        ((fun i => differential direction (box.subtype x) (left i)),
         (fun i => differential direction (box.subtype x) (right i)))) ∧
      Module.finrank ℂ (box ⧸ S) = Module.finrank ℂ (LinearMap.range stack) := by
  intro tensor allRows stack S
  have hs : LinearMap.ker stack = S := by
    ext x
    change stack x = 0 ↔ allRows x = 0
    constructor
    · intro h
      funext z
      change tensor x z.val = 0
      rcases cover z.val z.property with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [← hi]
        exact congrFun (congrArg Prod.fst h) i
      · rw [← hi]
        exact congrFun (congrArg Prod.snd h) i
    · intro h
      apply Prod.ext
      · funext i
        exact congrFun h ⟨left i, hl i⟩
      · funext i
        exact congrFun h ⟨right i, hr i⟩
  refine ⟨hs, ?_⟩
  rw [← hs]
  refine ⟨stack.quotKerEquivRange, ?_, stack.quotKerEquivRange.finrank_eq⟩
  intro x
  exact stack.quotKerEquivRange_apply_mk x

end Q484.Tensor
