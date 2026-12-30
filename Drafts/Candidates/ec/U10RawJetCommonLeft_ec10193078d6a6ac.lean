import Q484.MixedFull.JetRowCosts
import Q484.MixedFull.CorrectedFrequency
import Q484.MixedFull.CommonRankBudget

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem Q484.Mixed.u10RawJetCommonLeft :
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Q484.Division NumberField IsDedekindDomain in
open scoped NumberField Classical in
∀ {L F I A W Χ : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
  [AddCommGroup I] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Fintype W]
  {d J : ℕ} (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
  [place.LiesOver (Ideal.span {(p : ℤ)})] (σ : F →+* ℂ) (R H ε : ℝ) (c bad : ℕ)
  (values : A × W → I → (Fin d → ℕ) → F),
  let X := JetIndex d J × I
  let Z := fun u => productJet J (values u)
  ∀ (ideal : Χ → A → W → Matrix X X ℂ),
  complexBallApproximation F → 0 < R → 1 + 2 * (c:ℝ) ≤ R →
  (bad:ℝ)*R^31 ≤ Fintype.card X →
  jetRowCosts p place J (fun u y n (_ : Unit) => values u y n) R c (H*Real.log 2) H H →
  (∀ χ r w, ∃ D E : Matrix X X ℂ, (Z (r,w)).map σ = ideal χ r w + D + E ∧
    D.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) →
  ∃ proj : Matrix X X F,
    let left := fun r w => Z (r,w) * proj
    ((1-proj).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(c:ℝ)) ∧
    ((bad+(1-proj).rank:ℕ):ℝ) ≤ (R^30)⁻¹ * Fintype.card X ∧
    (∀ χ r w, ∃ D E : Matrix X X ℂ, (left r w).map σ = ideal χ r w + D + E ∧
      D.rank ≤ bad + (1-proj).rank ∧ ∀ i j, ‖E i j‖ ≤ ε) ∧
    jointEnvelope (K := F) (fun z => ∃ r w i j, left r w i j = z) (H*Real.log 2) ∧
    (∀ r w (τ : F →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^H) ∧
    (∀ v r w i j, ‖algebraMap F (receiveField F p place v) (left r w i j)‖ ≤ (2:ℝ)^H) := by
  intro L F I A W Χ _ _ _ _ _ _ _ _ _ _ _ d J p _ place _ _ σ R H ε c bad values X Z ideal
  intro fw hR hc hb data raw
  obtain ⟨proj, hrank, hjoint, hrecv, harch⟩ :=
    Q484.Mixed.physicalJetCosts p place fw hR.le values data
  refine ⟨proj, hrank, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : ((bad+(1-proj).rank:ℕ):ℝ)*R^31 ≤
        (Fintype.card X:ℝ)*(1+2*(c:ℝ)) := by
      rw [Nat.cast_add, add_mul, mul_add, mul_one]
      exact add_le_add hb hrank
    have h := Q484.Mixed.commonRankLeft (C := 1) hR hsum (by simpa only [one_mul] using hc)
    simpa only [one_mul] using h
  · intro χ r w
    exact Q484.Mixed.corrected_frequency σ (Z (r,w)) proj (ideal χ r w) bad ε (raw χ r w)
  · apply hjoint.mono
    · rintro z ⟨r,w,i,j,hz⟩
      exact ⟨(r,w),i,j,hz⟩
    · exact le_rfl
  · exact fun r w τ i j => harch τ (r,w) i j
  · exact fun v r w i j => hrecv v (r,w) i j
