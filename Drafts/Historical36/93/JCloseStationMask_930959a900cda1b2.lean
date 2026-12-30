import JConnectCoordinateRank
namespace Q484.Tensor
open Module
variable {K E D ι κ : Type*} [Field K] [AddCommGroup E] [Module K E]

noncomputable def stationRowsMask (rowsA : ι → D) (rowsB : κ → D) :
    (D → K) →ₗ[K] (D → K) := by
  classical
  exact {
    toFun := fun y d => if d ∈ Set.range rowsA ∨ d ∈ Set.range rowsB then y d else 0
    map_add' := by
      intro y z
      funext d
      by_cases h : d ∈ Set.range rowsA ∨ d ∈ Set.range rowsB <;> simp [h]
    map_smul' := by
      intro c y
      funext d
      by_cases h : d ∈ Set.range rowsA ∨ d ∈ Set.range rowsB <;> simp [h] }

theorem stationRowsMask_rank_eq [FiniteDimensional K E]
    (tensor : E →ₗ[K] (D → K)) (rowsA : ι → D) (rowsB : κ → D) :
    finrank K (LinearMap.range
      ((LinearMap.pi (fun i => (LinearMap.proj (rowsA i) : (D → K) →ₗ[K] K).comp tensor)).prod
        (LinearMap.pi (fun j => (LinearMap.proj (rowsB j) : (D → K) →ₗ[K] K).comp tensor)))) =
      finrank K (LinearMap.range ((stationRowsMask rowsA rowsB).comp tensor)) := by
  classical
  let masked := (stationRowsMask rowsA rowsB).comp tensor
  have hoff : ∀ x d, d ∉ Set.range rowsA → d ∉ Set.range rowsB → masked x d = 0 := by
    intro x d hA hB
    simp [masked, stationRowsMask, hA, hB]
  have hleft (i : ι) : (LinearMap.proj (rowsA i) : (D → K) →ₗ[K] K).comp masked =
      (LinearMap.proj (rowsA i) : (D → K) →ₗ[K] K).comp tensor := by
    apply LinearMap.ext
    intro x
    change masked x (rowsA i) = tensor x (rowsA i)
    have hi : rowsA i ∈ Set.range rowsA := ⟨i,rfl⟩
    simp [masked,stationRowsMask,hi]
  have hright (j : κ) : (LinearMap.proj (rowsB j) : (D → K) →ₗ[K] K).comp masked =
      (LinearMap.proj (rowsB j) : (D → K) →ₗ[K] K).comp tensor := by
    apply LinearMap.ext
    intro x
    change masked x (rowsB j) = tensor x (rowsB j)
    have hj : rowsB j ∈ Set.range rowsB := ⟨j,rfl⟩
    simp [masked,stationRowsMask,hj]
  simpa only [hleft,hright] using fixedTensor_restrictedRows_rank_eq masked rowsA rowsB hoff
end Q484.Tensor
