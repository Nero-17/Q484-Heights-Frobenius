import Q484.Crystal.TraceTransportRamified

theorem Q484.n22BallCompletion (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    Q484.Crystal.traceTransportBall (v.adicCompletion F) =
      (v.adicCompletionIntegers F).toSubring := by
  apply Subring.ext
  intro x
  change ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1
  exact Valued.toNormedField.norm_le_one_iff (x := x)
