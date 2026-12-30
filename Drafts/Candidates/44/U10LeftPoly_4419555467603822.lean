import Q484.MixedFull.CorrectedFrequency
import Q484.MixedFull.CommonRankBudget
import Q484.MixedFull.RightNodes
import Q484.MixedFull.RealReceiveSample
import Q484.Local.EnvelopeIdeal

open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem Q484.Mixed.u10LeftPoly :
  ∀ {F I V R W P : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V] (places : Finset P)
  (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
  (embed : ∀ v, F →+* Kv v) (point : ∀ v, V → Kv v)
  (σ₀ : F →+* ℂ) (ideal : R → W → Matrix I I ℂ)
  (π : P → Equiv.Perm I) (raw : R × W → Matrix I I (MvPolynomial V F))
  (A : R × W → Matrix I I F) (proj U : Matrix I I F)
  (lift : P → R × W → Matrix I I F) (original : ∀ v, R × W → Matrix I I (Kv v))
  (m bad deleted degree gridPower sz : ℕ) (scale b₀ z T C b : ℝ)
  (grid : P → V → Fin sz → ℤ),
  let radius := Q484.Scales.smoothR m
  let left := fun r w => A (r,w) * proj
  let poly := fun v r w => Q484.Mixed.rightGrid (π v) (raw (r,w)) U (lift v (r,w))
  let sample := fun (v : ↥places) u => ((Q484.Local.waveShear (π v.val) (raw u)).map
    (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
  let residual := fun v u => (A u * proj).map (embed v) - original v u +
    sample v u * (1 - (Q484.Local.waveShear (π v.val) U).map (embed v))
  1 ≤ m → 1 ≤ radius → 0 ≤ scale → b₀ + 5 ≤ z →
  (((bad + (1 - proj).rank : ℕ) : ℝ) * radius^31 ≤ (Fintype.card I : ℝ) * b) →
  b ≤ C * radius →
  (∀ r w, ∃ L E : Matrix I I ℂ, (A (r,w)).map σ₀ = ideal r w + L + E ∧
    L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*radius^T))) →
  (∀ u i j, (raw u i j).totalDegree ≤ degree) →
  (∀ v u, ((A u).map (embed v) - original v u).rank ≤ deleted) →
  (∀ (v : ↥places) u, ((lift v.val u).map (embed v)).rank ≤ (residual v u).rank) →
  (∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-30*scale)) →
  (∀ v u i j, ‖(residual v u - (lift v.val u).map (embed v)) i j‖ ≤ (2:ℝ)^(-30*scale)) →
  (((degree:ℝ)+1)^Fintype.card V * ((2:ℝ)^(scale*radius^b₀) *
    (((m:ℝ)^gridPower)^degree)^Fintype.card V) ≤ (2:ℝ)^(scale*radius^(z-1))) →
  (∀ v ∈ places, Q484.Local.jointEnvelope (K := F)
    (fun x => ∃ r w i j a, (poly v r w i j).coeff a = x) (scale*radius^b₀*Real.log 2)) →
  (∀ v ∈ places, ∀ (τ : F →+* ℂ) r w i j a,
    ‖τ ((poly v r w i j).coeff a)‖ ≤ (2:ℝ)^(scale*radius^b₀)) →
  (∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^gridPower) →
  let left₁ := fun v (i : V → Fin sz) r w =>
    (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : F)))
  (((bad + (1 - proj).rank : ℕ) : ℝ) ≤ C*(radius^30)⁻¹*Fintype.card I) ∧
  (∀ r w, ∃ L E : Matrix I I ℂ, (left r w).map σ₀ = ideal r w + L + E ∧
    L.rank ≤ bad + (1 - proj).rank ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*radius^T))) ∧
  (∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ degree) ∧
  (∀ v r w i j, ‖embed v (left r w i j) -
    MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (poly v.val r w i j))‖ ≤ (2:ℝ)^(-30*scale)) ∧
  (∀ v ∈ places, ∀ i, ∃ D : Ideal (NumberField.RingOfIntegers F), D ≠ ⊥ ∧
    Q484.Smooth.normalizedLogNorm D ≤ scale*radius^(z-1)*Real.log 2 ∧
    (∀ r w x y, Q484.Smooth.IdealClears D (left₁ v i r w x y)) ∧
    ∀ r w (τ : F →+* ℂ) x y, ‖τ (left₁ v i r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1))) ∧
  ∀ v ∈ places, ∀ i r w (τ : F →+* ℂ),
    ((left₁ v i r w).map τ -
      ((Q484.Local.waveShear (π v) (raw (r,w))).map
        (MvPolynomial.eval (fun a => (grid v a (i a) : F)))).map τ).rank ≤
      deleted + (1 - proj).rank + 2 * (1 - U).rank := by
  intro F I V R W P _ _ _ _ _ _ places Kv _ _ embed point σ₀ ideal π raw A proj U
  intro lift original m bad deleted degree gridPower sz scale b₀ z T C b grid
  intro radius left poly sample residual hm hr hs hz hp hc hfreq hd hu hres ht hl
  intro size envelope arch hgrid left₁
  obtain ⟨degrees, approx, ranks⟩ := Q484.Mixed.rightGrid_family places Kv embed point
    π raw A proj U lift original deleted degree ((2:ℝ)^(-30*scale)) hd hu hres ht hl
  have dp : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ degree :=
    fun v hv r w => degrees v hv (r,w)
  refine ⟨Q484.Mixed.commonRankLeft (zero_lt_one.trans_le hr) hp hc,
    fun r w => Q484.Mixed.corrected_frequency σ₀ (A (r,w)) proj (ideal r w) bad _
      (hfreq r w), dp, fun v r w => approx v (r,w), ?_, ?_⟩
  · refine Q484.Mixed.realReceiveSample (gridPower := gridPower) places poly degree
      scale b₀ z hm hr hs hz size ?_ dp arch grid hgrid
    intro v hv
    obtain ⟨D, hn, hcost, clear⟩ := Q484.Local.jointEnvelope.ideal (envelope v hv)
    exact ⟨D, hn, hcost, fun r w i j a => clear _ ⟨r,w,i,j,a,rfl⟩⟩
  · intro v hv i r w τ
    exact ranks v hv (r,w) (fun a => (grid v a (i a) : F)) τ
