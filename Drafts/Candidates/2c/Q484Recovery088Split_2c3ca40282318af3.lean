import JV10Cover1712

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2200000

theorem boxInteriorKernel088 {K E T F : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F] [AddCommGroup T] [Module K T]
    (box : Submodule K E) (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    (first : F × ↥(jetIndices d J) → Prop) :
    let tensor := (differential direction).comp box.subtype
    let proj := fun z : F × ↥(jetIndices d J) =>
      (LinearMap.proj z : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let interior := fun z : F × ↥(jetIndices d J) => z.2.val ∈ jetIndices d (J-L^k*m)
    let A := fun i : {z // interior z ∧ first z} => proj i.val
    let B := fun i : {z // interior z ∧ ¬ first z} => proj i.val
    let allRows := LinearMap.pi (fun i : {z // interior z} => proj i.val)
    LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B)) = LinearMap.ker allRows ∧
      R^18 * (finrank K (LinearMap.range tensor) + finrank K (LinearMap.ker allRows)) ≤
        R^18 * finrank K box + Fintype.card F * (jetIndices d J).card := by
  intro tensor proj interior A B allRows
  have eq : LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B)) =
      LinearMap.ker allRows := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hb⟩ := (rectStackStations A B x).mp hx
      apply LinearMap.mem_ker.mpr
      funext i
      change proj i.val x = 0
      by_cases h : first i.val
      · exact ha ⟨i.val,i.property,h⟩
      · exact hb ⟨i.val,i.property,h⟩
    · intro hx
      have zero (z : F × ↥(jetIndices d J)) (hz : interior z) : proj z x = 0 :=
        congrFun (LinearMap.mem_ker.mp hx) ⟨z,hz⟩
      exact (rectStackStations A B x).mpr
        ⟨fun i => zero i.val i.property.1, fun i => zero i.val i.property.1⟩
  refine ⟨eq, ?_⟩
  rw [← eq]
  exact terminalSplitKernel1712 d J L k m R hd hJ hbudget tensor first

end Q484.Tensor
