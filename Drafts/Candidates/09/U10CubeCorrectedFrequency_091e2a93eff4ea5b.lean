import Q484.ChartPhysical.DivisionLeft
import Q484.Scales.PaperDefs

open Q484.ChartPhysical Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.Scales
open scoped Classical Fin.CommRing Matrix
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem Q484.ChartPhysical.u10CubeCorrectedFrequency :
open Q484.ChartPhysical Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.Scales in
open scoped Classical Fin.CommRing Matrix in
∀ {n m k cc : ℕ} [NeZero (m^k)] {β F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
  (τ : F →+* ℂ) (ζ : F) (_ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (T : ℝ),
  let d := Fintype.card (Fin 1 × Letter (Fin n))
  let G := Multiplicative (Fin d → ZMod (m^k))
  let J := jetOrder m
  let R := smoothR m
  let Y := JetIndex d J × FullGrid (Fin n) (m^k)
  let X := JetIndex d J × G
  let e := divisionJetEquiv n (m^k) J
  (2:ℝ)^31 ≤ R →
  ∀ (raw : BoundedFrequency d m → Matrix Y Y F) (proj : Matrix Y Y F),
  (∀ w, ∃ D E : Matrix Y Y ℂ,
    (raw w * proj).map τ =
      shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) (m^k)) d J) 1
        (physicalJet (N := m^k) (flattenShift n) period t mark (-w.val)) + D + E ∧
    D.rank * ⌊R⌋₊^31 ≤ (2*cc+2) * Fintype.card Y ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E‖ ≤ (2:ℝ)^(-(m:ℝ)*R^T)) →
  let left := fun (_ : Fin k × β) (w : BoundedFrequency d m) => (raw w * proj).submatrix e e
  ∃ bad : ℕ, (bad : ℝ) ≤ ((2*cc+2 : ℕ) : ℝ) * (R^30)⁻¹ * Fintype.card X ∧
    ∀ χ : G → G →* Fˣ, (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ r w, ∃ L B : Matrix X X ℂ,
        (left r w).map τ =
          frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun _ => shiftBasisMatrix (flattenShift n) period t mark) J r w + L + B ∧
        L.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)) := by
  intro n m k cc _ β F V _ _ _ period t mark τ ζ hζ T d G J R Y X e hR raw proj phys left
  have hr : 2 ≤ R := le_trans (by norm_num : (2:ℝ) ≤ 2^31) hR
  have hp : 0 < R := by linarith
  have hf : R ≤ 2 * (⌊R⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one R]
  have hpow : R^30 ≤ (⌊R⌋₊ : ℝ)^31 := by
    have h := pow_le_pow_left₀ hp.le hf 31
    rw [mul_pow, pow_succ R 30] at h
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2^31)
    exact (show (2:ℝ)^31 * R^30 ≤ R^30 * R by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hR (by positivity)).trans h
  let budget := ((2*cc+2 : ℕ) : ℝ) * (R^30)⁻¹ * Fintype.card X
  refine ⟨⌊budget⌋₊, Nat.floor_le (by unfold budget; positivity), ?_⟩
  intro χ hχ r w
  obtain ⟨D,E,he,hd,heps⟩ := phys w
  refine ⟨D.submatrix e e, E.submatrix e e, ?_, ?_, ?_⟩
  · rw [← divisionLeftIdeal period t mark τ ζ hζ χ hχ r w J]
    exact congrArg (fun A : Matrix Y Y ℂ => A.submatrix e e) he
  · rw [Matrix.rank_submatrix]
    apply Nat.le_floor
    have hh : (D.rank : ℝ) * (⌊R⌋₊ : ℝ)^31 ≤ ((2*cc+2 : ℕ) : ℝ) * Fintype.card Y := by
      exact_mod_cast hd
    have hc : Fintype.card X = Fintype.card Y := Fintype.card_congr e
    unfold budget
    rw [hc, mul_right_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < R^30)).mpr
      ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg D.rank)).trans hh)
  · intro i j
    let A := Matrix.toEuclideanCLM (𝕜 := ℂ) E
    let x : EuclideanSpace ℂ Y := WithLp.toLp 2 (Pi.single (e j) (1 : ℂ))
    have hx : ‖x‖ = 1 := by simp [x]
    have row : (A x).ofLp (e i) = E (e i) (e j) := by
      dsimp only [A]
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [x, Matrix.mulVec, dotProduct, Pi.single_apply]
    change ‖E (e i) (e j)‖ ≤ _
    rw [← row]
    have hb : ‖A x‖ ≤ ‖A‖ := by simpa only [hx,mul_one] using A.le_opNorm x
    rw [neg_mul] at heps
    exact (PiLp.norm_apply_le (A x) (e i)).trans (hb.trans heps)
