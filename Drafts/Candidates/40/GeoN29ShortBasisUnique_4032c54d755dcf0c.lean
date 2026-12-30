import GeoN29ShortBasis

namespace Q484.Height.GeoN29

theorem shortBasisUnique : ∀ {k V : Type} [Field k] [AddCommGroup V] [Module k V] (v : (k × k) ≃ₗ[k] V) (c : k),
    ∃ b : Module.Basis (Fin 2) k V, b 0 = v (1, 0) ∧ b 1 = v (-c, 1) ∧
      (∀ d : Module.Basis (Fin 2) k V, d 0 = v (1, 0) → d 1 = v (-c, 1) → d = b) ∧
      ∀ T₀ : Module.End k V,
        (LinearMap.toMatrix b b T₀).transpose =
          (!![1,0;-c,1] : Matrix (Fin 2) (Fin 2) k) *
          !![(v.symm (T₀ (v (1,0)))).1, (v.symm (T₀ (v (1,0)))).2;
             (v.symm (T₀ (v (0,1)))).1, (v.symm (T₀ (v (0,1)))).2] *
          (!![1,0;c,1] : Matrix (Fin 2) (Fin 2) k) := by
  intro k V _ _ _ v c
  obtain ⟨b, zero, one, action⟩ := shortBasis v c
  refine ⟨b, zero, one, ?_, action⟩
  intro d d₀ d₁
  apply Module.Basis.eq_of_apply_eq
  intro i
  fin_cases i
  · exact d₀.trans zero.symm
  · exact d₁.trans one.symm

end Q484.Height.GeoN29
