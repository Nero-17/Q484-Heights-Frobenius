import N15BinaryOrbitNear
import N15BinarySourceSampleCount
import N15BinaryCommonSourceModel


namespace Q484.Quant
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

open Filter
theorem n15BinaryStoppedSourceCount :
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.OnePlaceFull Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare NumberField Q484.Stopping Q484.Main in
open scoped Classical NumberField Matrix in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}
    {x : QuantitativeInput r u E z} (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : Fin d ≃ Letter ι) {A C : ℝ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u),
    let k := Fintype.card ι * r
    let a := exponent d k
    ∀ {β L : ℝ}, 0 < L →
    (∀ w : ℕ, w ≤ u-j → a*((1+x.θ)*(k:ℝ))*w < L) →
    let D₂ := fun n i => (x.powerStage A n i) ^ ((⌊Real.log 2 * (x.powerStage A n i) ^ β / Real.log (x.powerStage A n i)⌋₊ : ℝ) / L)
    PaperScale m (fun n => ⌈D₂ n (stage n)⌉₊) →
    Tendsto (fun n => D₂ n j) atTop atTop →
    Tendsto (fun n => Real.log (D₂ n j) / x.powerStage A n j) atTop (nhds 0) →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (D₂ n j)) atTop (nhds 0) →
    ∀ (hτ : τ ≠ 0) (hu : U.det ≠ 0) (hk : 2 ≤ k) (ht : 0 < x.θ) (ht1 : x.θ < 1)
    (e₁ : ℕ) (Z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (E₀ c K₀ C₀ : ℝ) (hz : 41 ≤ Z) (hE : 2*(2*(Z+1)+1) ≤ E₀)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ Z) (hC₀ : 0 ≤ C₀)
    (cost T C₂ : ℝ) (hT : 49 ≤ T) (hcost : 46 ≤ cost) (huz : cost+2 ≤ Z),
    ∀ᶠ n in atTop, stage n = j →
      let y := x.powerStage A n
      let D := ⌈D₂ n j⌉₊
      let rows := powerForms k τ U v C (y (u-1)) y j
      let N := m n ^ k
      ∀ [NeZero N] {B F : Type} [Field B] [NumberField B] [Field F] [NumberField F]
        [Algebra B F] [IsScalarTower ℚ B F] [Fintype (F ≃ₐ[B] F)]
        (imag : B), imag ^ 2 = -1 →
      ∀ (act : (F ≃ₐ[B] F) →* CoordinateAut (TensorWord ι k) N)
        (g : (F ≃ₐ[B] F) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
        (mat : (F ≃ₐ[B] F) → ((Letter ι → ZMod N) ≃ₗ[ZMod N] (Letter ι → ZMod N))),
        (∀ γ, act γ = orderedTensor (ZMod N) (Letter ι) k (mat γ)) →
        (∀ γ, g γ = reindexUnit e (mat γ)) →
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m n : ℝ)^e₁ →
        Q484.Local.complexBallApproximation F →
        CommonSource (k:=k) (d:=d) (m:=m n) (F:=F) B x.θ D K₀ C₀ (cost-1) T C₂ g
          ((periodDiagonal τ U * jetMatrix v).submatrix e e)ᵀ →
        ∀ S : AddSubgroup (TensorWord ι k → ZMod N), S.index = m n →
          sampledBounds (sample k τ U v) (m n) k N S →
          ∀ G : Finset (F ≃ₐ[B] F), (∀ γ ∈ G, γ ≠ 1 ∧ FrequencyBudget
            (S.map (act γ).toAddEquiv.toAddMonoidHom)
            ((integralSolutions rows).toAddSubgroup.map (reduceIntegral N))
            (⌈y j⌉₊ ^ ⌊Real.log 2 * (y j) ^ β / Real.log (y j)⌋₊)) →
            (G.card : ℝ) < ((D : ℝ) ^ (-exponent d k)) * (Module.finrank ℚ F : ℝ) := by
  classical
  intro ι K _ _ _ _ _ _ r u E z x hr d hd e A C hA hsize τ U v p stage q m stop j hj
  intro k a β L hL gap D₂ scale top sub row hτ hu hk ht ht1 e₁ Z targets data ext flux seed
  intro E₀ c K₀ C₀ hz hE hc hzc hC₀ cost T C₂ hT hcost huz
  obtain ⟨η,hη,near⟩ := n15BinaryOrbitNear hr hd e hA hsize stop j hj
    (β:=β) (L:=L) hL gap scale top sub row
  have model := n15BinaryCommonSourceModel (k:=k) e hτ hu v
    (y:=fun n => x.powerStage A n (stage n)) (β:=β) (lam:=L) scale
  have count := n15BinarySourceSampleCount ht ht1
    (y:=fun n => x.powerStage A n (stage n)) (β:=β) (lam:=L)
    scale hk e τ U v e₁ (c₀:=1) one_pos Z targets data ext flux seed
    1 E₀ c K₀ C₀ η hη hz hE hc hzc hC₀ (cost-1) T 1 C₂ hT (by linarith) (by linarith)
  filter_upwards [near,model,count] with n hn hm hc'
  intro hjn y D rows N nz B F _ _ _ _ _ _ _ imag himag act g mat hact hg field ball src
  simp only [hjn] at hm hc'
  have modl := hm imag himag (θ:=x.θ) (K₀:=K₀) (C₀:=C₀) (u:=cost) (T:=T) (C:=C₂)
    E₀ e₁ g field ball src
  apply hc' rows act g modl
  intro S γ hfreq
  rw [hact γ] at hfreq
  exact hn hjn S g γ (mat γ) (hg γ) hfreq

end Q484.Quant
