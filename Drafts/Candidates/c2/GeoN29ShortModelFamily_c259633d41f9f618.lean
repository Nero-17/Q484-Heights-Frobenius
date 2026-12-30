import GeoN29ShortBasis
import GeoN29ShortSign
import GeoN29ShortForward

namespace Q484.Height.GeoN29

theorem shortModelFamily {k L R S V H : Type} [Field k] [Field L] [CommRing R]
    [Algebra k L] [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (E : WeierstrassCurve k) (W : S → WeierstrassCurve R) (f : R →+* L)
    (v : (k × k) ≃ₗ[k] V) :
    ∃ b : Module.Basis (Fin 2) k V,
      b 0 = v (1, 0) ∧ b 1 = v (-(E.b₂ / 12), 1) ∧
      (∀ T₀ : Module.End k V,
        (LinearMap.toMatrix b b T₀).transpose =
          (!![1,0;-(E.b₂ / 12),1] : Matrix (Fin 2) (Fin 2) k) *
          !![(v.symm (T₀ (v (1,0)))).1, (v.symm (T₀ (v (1,0)))).2;
             (v.symm (T₀ (v (0,1)))).1, (v.symm (T₀ (v (0,1)))).2] *
          (!![1,0;E.b₂ / 12,1] : Matrix (Fin 2) (Fin 2) k)) ∧
      ∀ (s : S) (w : Module.Basis (Fin 2) L H)
        (e : TensorProduct k L V ≃ₗ[L] H) (C : S → Matrix (Fin 2) (Fin 2) L),
        (W s).map f = E.map (algebraMap k L) →
        (LinearMap.toMatrix (((Module.Basis.finTwoProd k).map v).baseChange L)
          w e.toLinearMap).transpose = C s →
        (LinearMap.toMatrix (b.baseChange L) w e.toLinearMap).transpose =
          (!![1,0;-(f (W s).a₁ ^ 2 + 4 * f (W s).a₂) / 12,1] :
            Matrix (Fin 2) (Fin 2) L) * C s := by
  obtain ⟨b, zero, one, action⟩ := shortBasis v (E.b₂ / 12)
  refine ⟨b, zero, one, action, ?_⟩
  intro s w e C same long
  exact shortForward v (E.b₂ / 12) b zero one w e s
    (fun t => -(f (W t).a₁ ^ 2 + 4 * f (W t).a₂) / 12) C
    (shortSign E W f s same) long

end Q484.Height.GeoN29
