import JMapSevenN9CosetHyperplaneDimension
import JMapSevenN9ZeroDimensionalCosets

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart TopologicalSpace Topology
open scoped CategoryTheory.MonObj Classical ENat
namespace Q484.Local
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem n9DimPred {d : WithBot ℕ∞} {u : ℕ} (h : d < ((u+1 : ℕ) : WithBot ℕ∞)) :
    d ≤ (u : WithBot ℕ∞) := by
  by_cases hd : d = ⊥
  · exact hd.le.trans bot_le
  obtain ⟨m,rfl⟩ := WithBot.ne_bot_iff_exists.mp hd
  have hm : m < ((u+1 : ℕ) : ℕ∞) := WithBot.coe_lt_coe.mp h
  change (↑m : WithBot ℕ∞) ≤ ↑(u : ℕ∞)
  apply WithBot.coe_le_coe.mpr
  change m ≤ (u : ℕ∞)
  cases m using ENat.recTopCoe with
  | top => exact (not_top_lt hm).elim
  | coe n => exact ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hm))

section
variable {X H U : Type} [TopologicalSpace X] (cut : H → Set X) (good : H → Prop)
    (ev : U → X) (hit : U → Prop)

def N9CutChain : List H → Set X → Set X → Prop
  | [], W, Z => W = Z
  | f :: fs, W, Z =>
    let V := W ∩ cut f
    good f ∧ IsClosed W ∧ 0 < topologicalKrullDim W ∧ IsClosed V ∧
      topologicalKrullDim V < topologicalKrullDim W ∧
      (∀ x, hit x → (ev x ∈ V ↔ ev x ∈ W)) ∧ N9CutChain fs V Z
