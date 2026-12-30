import Q484.QuantFull.OrbitSourceCount
import Q484.QuantFull.StoppedCount

namespace Q484.Quant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

open Filter Q484.QuantTheta
open scoped Classical

theorem n15BinarySourceSampleCount :
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.OnePlaceFull Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare NumberField Q484.Stopping Q484.Main in
open scoped Classical NumberField in
∀ {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) {M : ℕ → ℕ} {y : ℕ → ℝ} {β lam : ℝ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {k d : ℕ} (scale : PaperScale M (fun i => ⌈y i ^ ((⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊ : ℝ) / lam)⌉₊))
    (hk : 2 ≤ k) (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (e₁ : ℕ) {c₀ : ℕ} (hc₀ : 0 < c₀) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E c K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+1+2 ≤ z),
    ∀ᶠ i in atTop,
    let r := ⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊
    let D := ⌈y i ^ ((r : ℝ) / lam)⌉₊
    ∀ [NeZero (M i ^ k)] {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
      [Algebra L K] [IsScalarTower ℚ L K] [Fintype (K ≃ₐ[L] K)]
      (rows : Set (TensorWord ι k → ℤ))
      (act : (K ≃ₐ[L] K) →* CoordinateAut (TensorWord ι k) (M i^k))
      (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (M i^k)))ˣ),
      let w := periodVector τ U v ∘ e
      ModelAt L K k d (M i) ((D:ℝ)^((1+θ)/2)) e₁ power c₀ E K₀ C₀ u T A C ⊥ g w →
      (∀ (S : AddSubgroup (TensorWord ι k → ZMod (M i^k))) (γ : K ≃ₐ[L] K),
        FrequencyBudget (S.map (act γ).toAddEquiv.toAddMonoidHom)
          ((integralSolutions rows).toAddSubgroup.map (reduceIntegral (M i^k))) (⌈y i⌉₊ ^ r) →
        Q484.QuantTheta.moving θ (m := M i)
          (S.map (permute (wordEquiv k e) (M i^k)).toAddMonoidHom) g w D η γ) →
      ∀ S : AddSubgroup (TensorWord ι k → ZMod (M i^k)), S.index = M i →
        sampledBounds (sample k τ U v) (M i) k (M i^k) S →
        ∀ B : Finset (K ≃ₐ[L] K), (∀ γ ∈ B, γ ≠ 1 ∧ FrequencyBudget
          (S.map (act γ).toAddEquiv.toAddMonoidHom)
          ((integralSolutions rows).toAddSubgroup.map (reduceIntegral (M i^k))) (⌈y i⌉₊ ^ r)) →
          (B.card : ℝ) < ((D : ℝ) ^ (-exponent d k)) * (Module.finrank ℚ K : ℝ) := by
  intro θ ht ht1 M y β lam ι _ _ k d scale hk e τ U v e₁ c₀ hc₀ z targets data ext flux seed
    power E c K₀ C₀ η hη hz hE hc hzc hC₀ u T A C hT hu huz
  filter_upwards [orbitSourceCount ht ht1 scale hk e τ U v e₁ hc₀ z targets data ext flux seed
    power E c K₀ C₀ η hη hz hE hc hzc hC₀ u T A C hT hu huz] with i est
  intro r D nz L K _ _ _ _ _ _ _ rows act g w model near S hi hs B hB
  refine lt_of_le_of_lt ?_ (est (L := L) (K := K) S g hi hs model)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro γ hγ
  obtain ⟨hne, hfreq⟩ := hB γ hγ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, near S γ hfreq⟩

end Q484.Quant
