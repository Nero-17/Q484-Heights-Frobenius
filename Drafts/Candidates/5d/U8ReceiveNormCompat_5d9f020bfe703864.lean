import Q484.Local.ReceiveScale
import Q484.Local.GroupRankNormalized
theorem Q484.Local.u8ReceiveNormCompat : (
open NumberField IsDedekindDomain Q484.Division Q484.Local in
∀ {Base : Type} [Field Base] [NumberField Base]
  (F : Type) [Field F] [NumberField F] [Algebra Base F]
  (p : ℕ) [hp : Fact p.Prime]
  (place : Ideal (𝓞 Base)) [place.IsMaximal]
  [hw : place.LiesOver (Ideal.span {(p : ℤ)})],
  let V := ↥(primesOverFinset place (𝓞 F))
  let prime := fun v : V => vPrime (NeZero.ne place) v
  let places := fun v : V => FinitePlace.mk (prime v)
  let Completion := fun v : V => receiveField F p place v
  (∀ v : V, ∃ w : FinitePlace ℚ,
    (∀ z : ℚ, groupRankAbs (places v) (algebraMap ℚ F z) = w z) ∧ w (p : ℚ) < 1) →
  (∀ w : FinitePlace ℚ, w (p : ℚ) < 1 → w (p : ℚ) = (1 : ℝ) / (p : ℝ)) →
  (∀ v : V, groupRankAbs (places v) (p : F) = (1 : ℝ) / (p : ℝ) →
    ballWeight p (prime v) * (Module.finrank ℚ F : ℝ) = groupRankDegree (places v) ∧
    ∀ z : F, groupRankAbs (places v) z = ‖algebraMap F (Completion v) z‖) →
  (∀ v : V, ∀ z : F, ‖algebraMap F (Completion v) z‖ ≤ 1 ↔ (prime v).valuation F z ≤ 1) ∧
  (∀ v : V, ∀ z : F, ‖algebraMap F (Completion v) z‖ ≤ groupRankAbs (places v) z) ∧
  (∀ v : V, ∀ z : F, ‖algebraMap F (Completion v) z‖ = groupRankAbs (places v) z) ∧
  ∀ {L : Type} [NontriviallyNormedField L] [Algebra Base L]
    (σ : V → F →ₐ[Base] L) (lift : ∀ v : V, Completion v →+* L),
    (∀ v, Isometry (lift v)) →
    (∀ v z, lift v (algebraMap F (Completion v) z) = σ v z) →
    ∀ v z, ‖σ v z‖ = groupRankAbs (places v) z
) := by
  intro Base _ _ F _ _ _ p hp place _ hw V prime places Completion restriction rational scale
  have eqNorm : ∀ v : V, ∀ z : F, ‖algebraMap F (Completion v) z‖ = Q484.Local.groupRankAbs (places v) z := by
    intro v z
    obtain ⟨w, hres, hlt⟩ := restriction v
    have hprime : Q484.Local.groupRankAbs (places v) (p : F) = (1 : ℝ) / (p : ℝ) := by
      simpa only [map_natCast] using (hres (p : ℚ)).trans (rational w hlt)
    exact ((scale v hprime).2 z).symm
  refine ⟨fun v z => Q484.Division.receive_ball F p place v z, fun v z => (eqNorm v z).le, eqNorm, ?_⟩
  intro L _ _ σ lift iso compat v z
  rw [← compat v z, ← eqNorm v z]
  simpa only [map_zero, dist_zero_right] using (iso v).dist_eq (algebraMap F (Completion v) z) 0
