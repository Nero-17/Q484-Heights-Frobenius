import Q484.Unnumbered.AllScale

namespace Q484.Tensor.U26
open Real Filter Asymptotics
open scoped Classical

noncomputable def exponent (m : ℝ) := ⌊(19/20 : ℝ) * (log m / log 2)⌋₊
noncomputable def cutoff (m : ℝ) := ⌊m ^ (9/10 : ℝ)⌋₊

def exceptional (m : ℝ) (z : ℤ) : Prop :=
  z = 0 ∨ z = 1 ∨ z = -((2 : ℤ)^exponent m) ∨
  ∃ a : ℕ, 0 < a ∧ (a : ℤ) ∣ (2 : ℤ)^exponent m ∧
    ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ (cutoff m : ℤ)

