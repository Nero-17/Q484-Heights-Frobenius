import Q484.SignedFull.DirectRegChosenSampled
open Q484.HeightGrid Q484.HeightGrid.Direct Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Q484.General Q484.TraceNext Matrix MvPolynomial
set_option maxHeartbeats 2000000 in
theorem Q484.HeightGrid.n4MarkedExactRegister :
∀ {I J F : Type} [Field F] [CharZero F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
  (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (hu : U.det ≠ 0)
  {t D : ℕ} (i : MarkParam I J → Fin (t*D+1))
  {H b N s m d k digits rank : ℕ} {degree cap budget tol : ℝ}
  (A : (sliceWords b s × sliceEndpoint H b N s) → sliceEndpoint H b N s → Q484.HeightGrid.Word I J r → MvPolynomial (MarkParam I J) F),
  (∀ y : MarkPower I J r, ‖y‖ ≤ chosenGridBound r U f a (t*D+1) →
    ∃ ca ci : ℕ, physicalTileShape m degree d k ca ci ∧
      RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol
        (Matrix.of fun l j => correctedSite row col r a σ U n hn (canonicalFrame U hu) hu i (A l j) y)) →
  ∃ ca ci : ℕ, physicalTileShape m degree d k ca ci ∧
    RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol
      ((Matrix.of fun l j => eval (fun z => gridNode F (i z)) (Q484.HeightGrid.contract row col r f a (A l j))).map σ) := by
  intro I J F _ _ _ _ _ _ _ _ row col r f a σ U n hn hu t D i H b N s m d k digits rank degree cap budget tol A models
  have bound := (chosenGridNorm row col r U f a t D 0 rfl).2 i
  obtain ⟨ca, ci, shape, model⟩ := models (gridTensor row col r U f a (some i))
    ((le_add_of_nonneg_right (by positivity)).trans bound)
  refine ⟨ca, ci, shape, ?_⟩
  have eq : ((Matrix.of fun l j => eval (fun z => gridNode F (i z))
      (Q484.HeightGrid.contract row col r f a (A l j))).map σ) =
      (Matrix.of fun l j => correctedSite row col r a σ U n hn (canonicalFrame U hu) hu i
        (A l j) (gridTensor row col r U f a (some i))) := by
    ext l j
    have e := correctedSite_error row col r f a σ U n hn (canonicalFrame U hu) hu
      (exists_frame U hu).choose_spec i (A l j) (gridTensor row col r U f a (some i)) 0 (by simp)
    rw [mul_zero, mul_zero] at e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
  rw [eq]
  exact model
