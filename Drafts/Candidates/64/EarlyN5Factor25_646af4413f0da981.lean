import JAB12N5B1

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem earlyN5Factor25 {K E F T ι κ : Type*} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    (left : ι → F × ↥(jetIndices d J)) (right : κ → F × ↥(jetIndices d J))
    (hl : ∀ i, (left i).2.val ∈ jetIndices d (J-L^k*m))
    (hr : ∀ i, (right i).2.val ∈ jetIndices d (J-L^k*m))
    (cover : ∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      (∃ i, left i = z) ∨ (∃ i, right i = z)) :
    let tensor := (differential direction).comp box.subtype
    let inner := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} => z.val
    let rows := LinearMap.pi (fun i =>
      (LinearMap.proj (inner i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let A := LinearMap.pi (fun i =>
      (LinearMap.proj (left i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let B := LinearMap.pi (fun i =>
      (LinearMap.proj (right i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let S := LinearMap.ker rows
    ∃ (u : (box ⧸ S) →ₗ[K] (ι → K)) (v : (box ⧸ S) →ₗ[K] (κ → K)),
      u.comp S.mkQ = A ∧ v.comp S.mkQ = B ∧
      finrank K (box ⧸ S) = finrank K (LinearMap.range (A.prod B)) ∧
      finrank K (LinearMap.range (A.prod B)) ≤ finrank K (LinearMap.range tensor) ∧
      R^18 * finrank K (LinearMap.range tensor) ≤
        R^18 * finrank K (LinearMap.range (A.prod B)) + Fintype.card F * (jetIndices d J).card := by
  intro tensor inner rows A B S
  have ha : S ≤ LinearMap.ker A := by
    intro x hx
    have h : rows x = 0 := hx
    change A x = 0
    funext i
    exact congrFun h ⟨left i, hl i⟩
  have hb : S ≤ LinearMap.ker B := by
    intro x hx
    have h : rows x = 0 := hx
    change B x = 0
    funext i
    exact congrFun h ⟨right i, hr i⟩
  refine ⟨S.liftQ A ha, S.liftQ B hb, ?_, ?_, ?_⟩
  · ext x i
    rfl
  · ext x i
    rfl
  · exact occurrenceStackedRankAB d J L k m R hd hJ hbudget box direction differential
      left right hl hr cover

end Q484.Tensor
