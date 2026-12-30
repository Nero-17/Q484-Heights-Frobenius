import Mathlib

namespace Q484.Height.GeoN29

theorem shortBasis {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (v : (k × k) ≃ₗ[k] V) (c : k) :
    ∃ b : Module.Basis (Fin 2) k V, b 0 = v (1, 0) ∧ b 1 = v (-c, 1) ∧
      ∀ T₀ : Module.End k V,
        (LinearMap.toMatrix b b T₀).transpose =
          (!![1,0;-c,1] : Matrix (Fin 2) (Fin 2) k) *
          !![(v.symm (T₀ (v (1,0)))).1, (v.symm (T₀ (v (1,0)))).2;
             (v.symm (T₀ (v (0,1)))).1, (v.symm (T₀ (v (0,1)))).2] *
          (!![1,0;c,1] : Matrix (Fin 2) (Fin 2) k) := by
  let shear : (k × k) ≃ₗ[k] (k × k) :=
    { toFun := fun x => (x.1 - c * x.2, x.2)
      invFun := fun x => (x.1 + c * x.2, x.2)
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro r x; ext <;> simp <;> ring }
  let b := (Module.Basis.finTwoProd k).map (shear.trans v)
  have zero : b 0 = v (1, 0) := by simp [b, shear]
  have one : b 1 = v (-c, 1) := by simp [b, shear]
  refine ⟨b, zero, one, ?_⟩
  intro T₀
  have first (x : V) : b.repr x 0 = (v.symm x).1 + c * (v.symm x).2 := by rfl
  have second (x : V) : b.repr x 1 = (v.symm x).2 := by rfl
  have decomp : ((-c, 1) : k × k) = (-c) • ((1, 0) : k × k) + (0, 1) := by
    ext <;> simp
  have vector : b 1 = (-c) • v (1, 0) + v (0, 1) := by
    rw [one, decomp, map_add, map_smul]
  ext i j
  simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j
  · change b.repr (T₀ (b 0)) 0 = _
    rw [first, zero]
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · change b.repr (T₀ (b 0)) 1 = _
    rw [second, zero]
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · change b.repr (T₀ (b 1)) 0 = _
    rw [first, vector]
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · change b.repr (T₀ (b 1)) 1 = _
    rw [second, vector]
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Q484.Height.GeoN29
