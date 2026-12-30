import Q484.QuantFull.IntegerLetters
import N15BinaryReceiver
import N15BinaryGridCutDistance
import N15BinaryLayerCutBudgets
namespace Q484.QuantTheta
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
open Q484.Quant Q484.Main Q484.Stopping Q484.Readout Q484.Scales Q484.MovingCompare Filter Q484.CompareFull Q484.Upper
open scoped Classical Matrix
theorem n15BinaryIntegerLetters :
open Q484.QuantTheta Q484.CompareFull Q484.OnePlaceFull Q484.Main Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Stopping in
open scoped Classical NumberField Matrix in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u₁ : ℕ} {E₁ : ℝ} {l₀ : ι → K}
    {seq : QuantitativeInput r u₁ E₁ l₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C₁ β L : ℝ} {b₁ : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b₁) (hC : ScaleBound b₁ u₁ C₁)
    (hsize : 4*(u₁:ℝ) ≤ A*(Real.log 2/40))
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {stage M q : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ}
    (hτ : τ ≠ 0) (hu : U.det ≠ 0)
    (stop : Stopped seq A C₁ τ U v p stage q M)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B) (himag : imag^2 = -1)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (C E : ℝ) (hE : 0 ≤ E)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (ιe : Fin d ≃ Letter ι) (j : ℕ) (hj : j < u₁),
    let k := Fintype.card ι * r
    let D₂ := fun n i => (seq.powerStage A n i) ^ ((⌊Real.log 2 * (seq.powerStage A n i) ^ β / Real.log (seq.powerStage A n i)⌋₊ : ℝ) / L)
    let D := fun n => (⌈D₂ n (stage n)⌉₊ : ℝ)
    (∀ w : ℕ, w ≤ u₁-j → exponent d k*((1+seq.θ)*(k:ℝ))*w < L) →
    Tendsto (fun n => D₂ n j) atTop atTop →
    Tendsto (fun n => (seq.rowBits A 4 n j : ℝ) / Real.log (D₂ n j)) atTop (nhds 0) →
    Tendsto (fun n => Real.log (D₂ n j) / seq.powerStage A n j) atTop (nhds 0) →
    ∃ accuracy η : ℝ, 0 < accuracy ∧ 0 < η ∧
    ∀ (len power : ℕ) (E₀ z c K₀ C₀ : ℝ) (initial : ℕ → ℝ),
    41 ≤ z → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    (∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) →
    ∀ (bound vcount : ℕ) (b cGrid : ℝ), b+2 ≤ cGrid → ∀ᶠ n in atTop, stage n = j →
      let y := seq.powerStage A n
      let F := powerForms k τ U v C₁ (y (u₁-1)) y j
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      letterGridExcluded seq.θ B M D k (exponent d k) p e C E accuracy d len power η E₀ z K₀ C₀ initial
        vcount b cGrid n (integerTest seq B ιe τ U v A C₁ j n (M n) bound) := by
  intro ι K _ _ _ _ _ _ r u₁ E₁ l₀ seq hs hr A C₁ β L b₁ hA hb hC hsize hβ hβ' hl stage M q τ U v p hτ hu stop B _ _ _ imag himag d hk hdim _ e C E hE targets data ext flux seed ιe j hj k D₂ D hgap htop hrow hsub
  obtain ⟨hp,recv⟩ := n15BinaryReceiver hs hr hA hb hC hβ hβ' hl stop.range
  obtain ⟨accuracy,hpos,run⟩ := Q484.ThetaPlace.fixedLettersComparison seq.ht seq.ht' B imag himag
    hp.m_top (tendsto_natCast_atTop_atTop.comp hp.D_top) hp.log_R hp.log_D hk hdim p e C E hE
    targets data ext flux seed
  obtain ⟨η,hη,bud⟩ := n15BinaryLayerCutBudgets seq hr hdim (wordEquiv k ιe)
    hA hsize hτ hu stop j hj hβ hβ' hl hgap hp.m_top htop hrow hsub
  refine ⟨accuracy,η,hpos,hη,?_⟩
  intro len power E₀ z c K₀ C₀ initial hz hE₀ hc hzc hC₀ hinit bound vcount b cGrid hbc
  have dist := n15BinaryGridCutDistance seq ιe B hτ hu stop j β L hp
    ((recv 1 one_pos).mono fun _ h => h.1) bound (max (E₀+3) accuracy + 2 + 1)
  filter_upwards [run len power η E₀ z c K₀ C₀ initial hη hz hE₀ hc hzc hC₀ hinit vcount b cGrid hbc,
    bud,dist,(seq.powerStage_tendsto (zero_lt_one.trans_le hA) hj).eventually window_product]
    with n exclude hn hd hpw
  intro hjn y F stable
  refine letterGridByTest exclude ?_
  rintro group value ⟨S,w,rfl,hbudget,hw,rfl⟩
  have hi := (Real.exp_le_exp.mpr hpw.2.1).trans ((Real.exp_log hpw.1).le.trans (Nat.cast_le.mpr hbudget.1))
  have hv := ((hn hjn S).2 stable hi).2
  have near := hd hjn stable w hw
  unfold D D₂
  rw [hjn]
  simp only [hjn] at near
  exact ⟨pull (wordEquiv k ιe) (equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (seq.c n))), hv, near⟩

end Q484.QuantTheta
