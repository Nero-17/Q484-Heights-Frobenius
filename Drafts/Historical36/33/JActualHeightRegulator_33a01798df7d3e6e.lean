import RegulatorUnitImage

namespace Q484.Height

theorem actualIntegerRegulatorImage {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Type} [Field L] [Algebra ℚ_[p] L]
    (B : Matrix I I ℤ) (G : Matrix I I ℚ_[p]) :
    let D := B.map (Int.castRingHom ℚ_[p])
    let M := D.transpose * G * D
    M.det = (B.det : ℚ_[p]) ^ 2 * G.det ∧
      ∃ (q : ℚ) (u : ℤ_[p]ˣ),
        (M.map (algebraMap ℚ_[p] L)).det =
          algebraMap ℚ_[p] L (((u : ℤ_[p]) : ℚ_[p]) * ((B.det : ℚ_[p]) ^ 2 * q)) := by
  intro D M
  have hd : D.det = (B.det : ℚ_[p]) :=
    ((Int.castRingHom ℚ_[p]).map_det B).symm
  have hm : M.det = (B.det : ℚ_[p]) ^ 2 * G.det := by
    unfold M
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd]
    ring
  obtain ⟨q,u,hu⟩ := actual_regulator_unit_image (L := L) G
  refine ⟨hm,q,u,?_⟩
  rw [← RingHom.map_det, hm, map_mul, RingHom.map_det (algebraMap ℚ_[p] L) G, hu]
  simp only [map_mul]
  ring

end Q484.Height
