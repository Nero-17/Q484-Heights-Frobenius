import JMapSevenU8NormalizedCommonCost
import AtlasN9OffsetRecoverCommonHeight
namespace Q484.Local
open scoped NumberField

set_option maxHeartbeats 3000000 in
theorem atlasN9OffsetNormalizedActual : open scoped NumberField in
∀ {F : Type} [Field F] [NumberField F] {G D S : Type} [Fintype G] [Fintype D] {t : G → ℕ} {n N : ℕ} [NeZero N] [DecidableEq G]
    [DecidableEq D] (fw : Q484.Local.fullBallApproximation F)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : Q484.Readout.FullGrid (Fin n) N ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, Q484.Local.groupRankHeight (F := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : NumberField.FinitePlace F → ℝ) (a : NumberField.InfinitePlace F → ℝ)
    (bad : ∀ g, NumberField.FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, NumberField.InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : NumberField.FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      max 1 (Q484.Local.groupRankAbs l (raw u g (i,k) (i,r))) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : NumberField.InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      max 1 ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ a l)
    (H₀ : ℝ) (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (total : ∀ s : Finset (NumberField.FinitePlace F),
      (∑ v ∈ s, Q484.Local.groupRankDegree v / Module.finrank ℚ F * b v) +
        (∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * a v) ≤ H₀),
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    ∃ C : Matrix (Q484.Readout.FullGrid (Fin n) N) (Q484.Readout.FullGrid (Fin n) N) F, ∃ blocks : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = Q484.Local.sumGrid idx blocks ∧
      (∀ g, (1 - blocks g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      Q484.Local.groupRankHeight (F := F) (fun z => ∃ u i j, (Q484.Local.sumGrid idx (raw u) * C) i j = z)
        (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : NumberField.FinitePlace F) u i j, Q484.Local.groupRankAbs v ((Q484.Local.sumGrid idx (raw u) * C) i j) ≤
        (2 : ℝ) ^ (b v + B + c * Real.logb 2 T.factorial)) ∧
      (∀ (s : Finset S) (x : S → F),
        ((∑ u ∈ s, x u • Q484.Local.sumGrid idx (raw u)) -
          ∑ u ∈ s, x u • (Q484.Local.sumGrid idx (raw u) * C)).rank ≤
            ∑ _g : G, c * Fintype.card D) ∧
      ∀ {V R : Type} (ρ₀ : R) (d : V → R → Fin n → ZMod N),
        let π := fun v => (Q484.Mixed.markGrid (d v ρ₀)).toEquiv
        let M := fun s => Q484.Local.sumGrid idx (raw s)
        let joint := fun z : F => (∃ s i j, (M s * C) i j = z) ∨
          (∃ v s i j, (Q484.Local.waveShear (π v) (M s) * Q484.Local.waveShear (π v) C) i j = z)
        Q484.Local.groupRankHeight (F := F) joint
          (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
        ∀ (w : NumberField.FinitePlace F) z, joint z →
          Q484.Local.groupRankAbs w z ≤ (2 : ℝ) ^ (b w + B + c * Real.logb 2 T.factorial) := by
  intro F field nf G D S fg fd t n N nz dg dd fw T c hT ht idx raw block H hh hrow
    b a bad bad' hc hc' reg reg' H₀ hb ha total B
  obtain ⟨C, blocks, eq, rk, loss, height, places, special⟩ :=
    u8NormalizedCommonCost fw T c hT ht idx raw block H hh hrow b a bad bad'
      hc hc' reg reg' H₀ hb ha total
  refine ⟨C, blocks, eq, rk, loss, height, places, special, ?_⟩
  intro V R ρ₀ d π M joint
  have allHeight : groupRankHeight (F := F)
      (fun z => ∃ τ : Equiv.Perm (Q484.Readout.FullGrid (Fin n) N), ∃ s i j,
        (waveShear τ (M s) * waveShear τ C) i j = z)
      (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) := by
    obtain ⟨f, arch, hf, ha', hfin, hinf, hcost⟩ := height
    refine ⟨f, arch, hf, ha', ?_, ?_, hcost⟩
    · rintro w z ⟨τ, s, i, j, h⟩
      rw [waveShear_mul] at h
      exact hfin w z ⟨s, τ i, τ j, h⟩
    · rintro w z ⟨τ, s, i, j, h⟩
      rw [waveShear_mul] at h
      exact hinf w z ⟨s, τ i, τ j, h⟩
  exact (atlasN9OffsetRecoverCommonHeight ρ₀ d M C
    (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T))
    (fun w => (2 : ℝ) ^ (b w + B + c * Real.logb 2 T.factorial)) allHeight (by
      intro τ w s i j
      rw [waveShear_mul]
      exact places w s (τ i) (τ j))).2

end Q484.Local
