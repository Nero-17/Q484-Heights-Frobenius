import GeoN32OriginalBound

namespace Q484.Height.GeoN29

theorem basisReturn {k L V H ι : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    (b d : Module.Basis (Fin 2) k V) (e : TensorProduct k L V ≃ₗ[L] H)
    (X : ι → Module.End L H) (F : IntermediateField k L)
    (h : ∀ a i j, LinearMap.toMatrix ((d.baseChange L).map e)
      ((d.baseChange L).map e) (X a) i j ∈ F)
    (hF : Algebra.trdeg k F ≤ 1) :
    Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun p : ι × Fin 2 × Fin 2 =>
        LinearMap.toMatrix ((b.baseChange L).map e) ((b.baseChange L).map e)
          (X p.1) p.2.1 p.2.2)) ≤ 1 := by
  have changeId (x y : Module.Basis (Fin 2) k V) :
      (LinearMap.toMatrix x y (LinearMap.id : V →ₗ[k] V)).map (algebraMap k L) =
        LinearMap.toMatrix ((x.baseChange L).map e) ((y.baseChange L).map e)
          (LinearMap.id : H →ₗ[L] H) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.map_repr,
      Module.Basis.baseChange_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
    rfl
  refine Q484.JointCrystal.geoN32OriginalBound F
    (LinearMap.toMatrix d b (LinearMap.id : V →ₗ[k] V))
    (LinearMap.toMatrix b d (LinearMap.id : V →ₗ[k] V))
    (fun a => LinearMap.toMatrix ((b.baseChange L).map e) ((b.baseChange L).map e)
      (X a)) ?_ ?_ hF
  · rw [changeId, changeId, ← LinearMap.toMatrix_comp]
    simp
  · intro a i j
    rw [changeId, changeId, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    simpa using h a i j

end Q484.Height.GeoN29
