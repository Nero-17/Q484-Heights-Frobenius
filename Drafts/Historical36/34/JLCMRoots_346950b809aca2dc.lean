import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

namespace Q484.JointCrystal

theorem cm_torus_nsmul_surjective {K I : Type*} [Field K] [IsAlgClosed K]
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun z : I → Additive Kˣ => n • z) := by
  intro y
  have roots (i : I) : ∃ u : Kˣ, u ^ n = (y i).toMul := by
    have ex : ∃ a : K, a ^ n = ((y i).toMul : K) := by
      apply IsAlgClosed.exists_pow_nat_eq
      exact hn.ne'
    obtain ⟨a, ha⟩ := ex
    have hne : a ≠ 0 := by
      intro h
      rw [h, zero_pow hn.ne'] at ha
      exact (y i).toMul.ne_zero ha.symm
    refine ⟨Units.mk0 a hne, Units.ext ?_⟩
    rw [Units.val_pow]
    exact ha
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice roots
  refine ⟨fun i => Additive.ofMul (u i), ?_⟩
  funext i
  rw [Pi.smul_apply]
  exact congrArg Additive.ofMul (hu i)

end Q484.JointCrystal
