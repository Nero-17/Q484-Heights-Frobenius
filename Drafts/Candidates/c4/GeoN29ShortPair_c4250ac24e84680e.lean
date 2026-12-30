import GeoN29ShortBasis
import GeoN29ShortForward

namespace Q484.Height.GeoN29

theorem shortPair {k L V H S : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (v : (k × k) ≃ₗ[k] V) (c : k)
    (w : Module.Basis (Fin 2) L H) (e : TensorProduct k L V ≃ₗ[L] H)
    (s : S) (a : S → L) (C : S → Matrix (Fin 2) (Fin 2) L)
    (sign : a s = -(algebraMap k L c))
    (long : (LinearMap.toMatrix (((Module.Basis.finTwoProd k).map v).baseChange L)
      w e.toLinearMap).transpose = C s) :
    ∃ b : Module.Basis (Fin 2) k V, b 0 = v (1, 0) ∧ b 1 = v (-c, 1) ∧
    (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
      (!![1,0;a s,1] : Matrix (Fin 2) (Fin 2) L) * C s ∧
      ∀ (T₀ : Module.End k V) (P₀ : Matrix (Fin 2) (Fin 2) k),
        P₀ =
          (!![1,0;-c,1] : Matrix (Fin 2) (Fin 2) k) *
          !![(v.symm (T₀ (v (1,0)))).1, (v.symm (T₀ (v (1,0)))).2;
             (v.symm (T₀ (v (0,1)))).1, (v.symm (T₀ (v (0,1)))).2] *
          (!![1,0;c,1] : Matrix (Fin 2) (Fin 2) k) →
        (LinearMap.toMatrix b b T₀).transpose = P₀ := by
  obtain ⟨b, zero, one, action⟩ := shortBasis v c
  refine ⟨b, zero, one, shortForward v c b zero one w e s a C sign long, ?_⟩
  intro T₀ P₀ hP
  exact (action T₀).trans hP.symm

end Q484.Height.GeoN29
