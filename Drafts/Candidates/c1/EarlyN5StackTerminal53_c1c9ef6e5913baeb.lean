import EarlyN5StackBudget52

namespace Q484.Tensor
open Q484.Smooth
open scoped Classical

theorem earlyN5StackTerminal53 {E F T I₁ I₂ X : Type}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Fintype F] [Fintype X]
    (basis : Module.Basis X ℂ E) (R : ℕ)
    (d J L k m : ℕ) (box : Submodule ℂ E) (direction : T)
    (differential : T →ₗ[ℂ] (E →ₗ[ℂ] (F × ↥(jetIndices d J) → ℂ)))
    (left : I₁ → F × ↥(jetIndices d J)) (right : I₂ → F × ↥(jetIndices d J))
    (hd : 0 < d) (hj : 0 < J) (hsize : R^18 * (d * (L^k*m)) ≤ J)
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
    R^18 * Module.finrank ℂ S ≤ R^18 * Module.finrank ℂ (LinearMap.ker (differential direction)) +
      Fintype.card F * (jetIndices d J).card ∧
    R^18 * Fintype.card X ≤ R^18 * (Module.finrank ℂ (LinearMap.range stack) +
      Module.finrank ℂ (LinearMap.ker (differential direction)) + Module.finrank ℂ (E ⧸ box)) +
        Fintype.card F * (jetIndices d J).card := by
  intro tensor allRows stack S
  apply earlyN5StackBudget52 basis R d J L k m box direction differential left right hl hr cover
  let bad := jetIndices d J \ jetIndices d (J-L^k*m)
  let read : LinearMap.ker stack →ₗ[ℂ] (F × ↥bad → ℂ) :=
    LinearMap.pi (fun i =>
      (LinearMap.proj (i.1, ⟨i.2.val, (Finset.mem_sdiff.mp i.2.property).1⟩) :
        (F × ↥(jetIndices d J) → ℂ) →ₗ[ℂ] ℂ).comp
          (tensor.comp (LinearMap.ker stack).subtype))
  have hsub : (LinearMap.ker read).map (LinearMap.ker stack).subtype ≤ LinearMap.ker tensor := by
    rintro _ ⟨x, hx, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext z
    change tensor x.val z = 0
    by_cases hz : z.2.val ∈ jetIndices d (J-L^k*m)
    · have h := LinearMap.mem_ker.mp x.property
      rcases cover z hz with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [← hi]
        exact congrFun (congrArg Prod.fst h) i
      · rw [← hi]
        exact congrFun (congrArg Prod.snd h) i
    · exact congrFun (LinearMap.mem_ker.mp hx)
        (z.1, ⟨z.2.val, Finset.mem_sdiff.mpr ⟨z.2.property, hz⟩⟩)
  have hk := (Submodule.equivMapOfInjective (LinearMap.ker stack).subtype
    (LinearMap.ker stack).subtype_injective (LinearMap.ker read)).finrank_eq.le.trans
      (Submodule.finrank_mono hsub)
  have hrank := (LinearMap.range read).finrank_le
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe] at hrank
  have ht := tensor.finrank_range_add_finrank_ker
  have hs := stack.finrank_range_add_finrank_ker
  have he := read.finrank_range_add_finrank_ker
  have raw : Module.finrank ℂ (LinearMap.range tensor) ≤
      Module.finrank ℂ (LinearMap.range stack) + Fintype.card F * bad.card := by omega
  have ratio : R^18 * bad.card ≤ (jetIndices d J).card := by
    apply Nat.le_of_mul_le_mul_right _ hj
    calc
      R^18 * bad.card * J = R^18 * (J * bad.card) := by ac_rfl
      _ ≤ R^18 * (d * (L^k*m) * (jetIndices d J).card) :=
        Nat.mul_le_mul_left _ (jet_terminal_ratio d J (L^k*m) hd)
      _ = R^18 * (d * (L^k*m)) * (jetIndices d J).card := by ac_rfl
      _ ≤ J * (jetIndices d J).card := Nat.mul_le_mul_right _ hsize
      _ = (jetIndices d J).card * J := Nat.mul_comm _ _
  change R^18 * Module.finrank ℂ (LinearMap.range tensor) ≤
    R^18 * Module.finrank ℂ (LinearMap.range stack) + Fintype.card F * (jetIndices d J).card
  refine (Nat.mul_le_mul_left (R^18) raw).trans ?_
  rw [Nat.mul_add, mul_left_comm (R^18) (Fintype.card F) bad.card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ratio) _

end Q484.Tensor
