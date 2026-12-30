import EarlyN5StackTerminal53

namespace Q484.Tensor
open Q484.Smooth
open scoped Classical

theorem earlyN5StackSplit54 {E F T X : Type}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Fintype F] [Fintype X]
    (basis : Module.Basis X ℂ E) (R : ℕ)
    (d J L k m : ℕ) (box : Submodule ℂ E) (direction : T)
    (differential : T →ₗ[ℂ] (E →ₗ[ℂ] (F × ↥(jetIndices d J) → ℂ)))
    (hd : 0 < d) (hj : 0 < J) (hsize : R^18 * (d * (L^k*m)) ≤ J)
    (first : F × ↥(jetIndices d J) → Prop) :
    let I₁ := {z : F × ↥(jetIndices d J) // z.2.val ∈ jetIndices d (J-L^k*m) ∧ first z}
    let I₂ := {z : F × ↥(jetIndices d J) // z.2.val ∈ jetIndices d (J-L^k*m) ∧ ¬ first z}
    let left := fun i : I₁ => i.val
    let right := fun i : I₂ => i.val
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
    R^18 * Module.finrank ℂ S ≤ R^18 * Module.finrank ℂ (LinearMap.ker (differential direction)) +
      Fintype.card F * (jetIndices d J).card ∧
    R^18 * Fintype.card X ≤ R^18 * (Module.finrank ℂ (LinearMap.range stack) +
      Module.finrank ℂ (LinearMap.ker (differential direction)) + Module.finrank ℂ (E ⧸ box)) +
        Fintype.card F * (jetIndices d J).card := by
  intro I₁ I₂ left right tensor allRows stack S
  apply earlyN5StackTerminal53 basis R d J L k m box direction differential left right hd hj hsize
    (fun i => i.property.1) (fun i => i.property.1)
  intro z hz
  by_cases h : first z
  · exact Or.inl ⟨⟨z, hz, h⟩, rfl⟩
  · exact Or.inr ⟨⟨z, hz, h⟩, rfl⟩

end Q484.Tensor
