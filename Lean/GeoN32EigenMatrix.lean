import GeoN30TraceProjectors

namespace GeoN32EigenMatrix

theorem eigenMatrix {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (A : Module.End k V) (a : k) (hd : Module.finrank k V = 2)
    (hsq : ∀ x, A (A x) = (a ^ 2) • x) (hsep : a ≠ -a)
    (hns : ∀ c : k, ¬ ∀ x : V, A x = c • x) :
    ∃ b : Module.Basis (Fin 2) k V,
      LinearMap.toMatrix b b A = Matrix.diagonal ![a, -a] ∧
      ∀ r s : k, LinearMap.toMatrix b b (r • (LinearMap.id : V →ₗ[k] V) + s • A) =
        Matrix.diagonal ![r + s * a, r - s * a] := by
  obtain ⟨b, h₀, h₁⟩ := GeoN30TraceProjectors.traceProjectors A a hd hsq hsep hns
  have e₀ : A (b 0) = a • b 0 := Module.End.mem_eigenspace_iff.mp h₀.1
  have e₁ : A (b 1) = (-a) • b 1 := Module.End.mem_eigenspace_iff.mp h₁.1
  refine ⟨b, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, e₀, e₁]
  · intro r s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, e₀, e₁, sub_eq_add_neg]

end GeoN32EigenMatrix
