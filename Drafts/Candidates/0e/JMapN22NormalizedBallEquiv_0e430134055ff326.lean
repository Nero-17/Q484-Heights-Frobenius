import JMapN22BallCompletion

theorem Q484.Crystal.n22NormalizedBallEquiv :
∀ (F : Type) [Field F] [NumberField F]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  (L : Type) [NormedField L] [IsUltrametricDist L]
  (g : v.adicCompletion F ≃+* L),
  (∀ x, ‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) →
    ∃ e : ↥(v.adicCompletionIntegers F) ≃+* ↥(Q484.Crystal.traceTransportBall L),
      ∀ x, (Q484.Crystal.traceTransportBall L).subtype (e x) =
        g ((algebraMap ↥(v.adicCompletionIntegers F) (v.adicCompletion F)) x) := by
  intro F _ _ v L _ _ g hle
  have mem (x : v.adicCompletion F) :
      x ∈ v.adicCompletionIntegers F ↔ ‖x‖ ≤ 1 := by
    change x ∈ (v.adicCompletionIntegers F).toSubring ↔ _
    rw [← Q484.n22BallCompletion F v]
    rfl
  refine ⟨{
    toFun := fun x => ⟨g x.val, (hle x.val).mpr ((mem x.val).mp x.property)⟩
    invFun := fun y => ⟨g.symm y.val, (mem _).mpr ((hle _).mp (by
      rw [g.apply_symm_apply]
      exact y.property))⟩
    left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
    map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
    map_add' := fun x y => Subtype.ext (map_add g x.val y.val)
  }, ?_⟩
  intro x
  rfl
