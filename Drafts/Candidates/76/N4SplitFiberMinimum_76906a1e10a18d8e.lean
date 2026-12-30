import N4PhysicalMinimumWidth
import Q484.SignedFull.SplitCommonPhysicalModels
import Q484.SignedFull.RegActualEmbedding

open Filter Q484.TraceNext Q484.Scales Q484.TraceFull Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Signed Q484.Criterion Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem Q484.TraceNext.n4SplitFiberMinimum :
open Q484.TraceNext Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Spectral Real Q484.Signed in
open scoped Classical in
∀ {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k)
    (initial : ℕ → ℝ)
    (hi : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (seq i):ℝ)^(-c))),
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    40 ≤ u ∧ ∀ {E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F : Type} [Field F] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ},
      Q484.CompareFull.Split.LocalizedLetters (deg i) E target power K Cside C S g direction τ I letters H b N s →
      ∀ {Y Base J : Type} [Field Y] [NumberField Y] [Field Base] [NumberField Base]
        [Algebra Base Y] [IsScalarTower ℚ Base Y] [FiniteDimensional Base Y] [IsGalois Base Y]
        [Nonempty (J × (Y →ₐ[ℚ] ℂ))] {digits : ℕ} {cap budget tol : ℝ}
        (sample : J → Matrix (sliceWords b s × sliceEndpoint H b N s) (sliceEndpoint H b N s) Y),
      let rank := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      0 < N →
      (∀ z ∈ Set.range (fun σ : Y →ₐ[ℚ] ℂ => fun a : Base => σ (algebraMap Base Y a)),
        ∃ τ₀ : Y →ₐ[ℚ] ℂ, (∀ a : Base, τ₀ (algebraMap Base Y a) = z a) ∧
          ∀ (γ : Y ≃ₐ[Base] Y) (j : J), ∃ ca ci : ℕ, physicalTileShape m (deg i) d k ca ci ∧
            RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol
              ((sample j).map (orbitEmbedding τ₀ γ))) →
      0 < H ∧ Fintype.card I = H*N^b ∧
      rank ≤ ⌊((N^b : ℕ) : ℝ)*H*((u:ℝ)^500)⁻¹⌋₊ ∧
      ∀ (j : J) (σ : Y →ₐ[ℚ] ℂ), ∃ ca ci : ℕ, 0 < ca ∧ 0 < ci ∧ N^b ≤ ca*ci ∧
        logb 2 ((ca:ℝ)*ci*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^205 ∧
        1000*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 ca-2*logb 2 H ∧ u^1000 ≤ ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol ((sample j).map σ) := by
  intro seq deg hm hdeg hr hlg k d hk hd ha initial hi
  filter_upwards [splitPhysicalStationDimensions hm hdeg hr hlg hk hd ha,
    n4PhysicalMinimumWidth (floor_scale hm hdeg hr hlg) k initial hi] with i dim fee
  intro m u
  refine ⟨dim.1, ?_⟩
  intro E target power K Cside C S g direction Ξ F _ τ I _ _ letters H b N s hlocal
    Y Base J _ _ _ _ _ _ _ _ hne digits cap budget tol sample rank hN fibers
  have models (j : J) (σ : Y →ₐ[ℚ] ℂ) :
      ∃ ca ci : ℕ, physicalTileShape m (deg i) d k ca ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol ((sample j).map σ) := by
    obtain ⟨τ₀, lift, orbit⟩ := fibers (fun a : Base => σ (algebraMap Base Y a)) ⟨σ, rfl⟩
    obtain ⟨γ, hg⟩ := regActualConjugate (Base := Base) τ₀ σ (fun a => (lift a).symm)
    rw [← hg]
    exact orbit γ j
  obtain ⟨j₀, σ₀⟩ := Classical.choice hne
  obtain ⟨_, _, hp, _⟩ := models j₀ σ₀
  obtain ⟨hh, _, _, hc, _⟩ := dim.2 hlocal hp
  refine ⟨hh, hc, ?_, ?_⟩
  · unfold rank
    rw [hc]
    exact fee (b := b) hh hN
  · intro j σ
    obtain ⟨ca, ci, ht, hx⟩ := models j σ
    obtain ⟨_, pa, pb, _, hv, vl, gap, lo⟩ := dim.2 hlocal ht
    exact ⟨ca, ci, pa, pb, hv, vl, gap, lo, hx⟩
