import Q484.SignedFull.CommonPhysicalModels
import N4PhysicalMinimumWidth

open Filter Q484.TraceNext Q484.Scales Q484.TraceFull Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Signed
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem Q484.TraceNext.n4PhysicalMinimumRegisterInputs :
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
    40 ≤ u ∧ ∀ {E : ℝ} {target : Option ℝ} {power : ℕ} {K C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F : Type} [Field F] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ},
      LocalizedLetters (deg i) E target power K C S g direction τ I letters H b N s →
      ∀ {ι : Type} [Nonempty ι] {digits : ℕ} {cap budget tol : ℝ}
        (sample : ι → Matrix (sliceWords b s × sliceEndpoint H b N s) (sliceEndpoint H b N s) ℂ),
      let rank := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      0 < N →
      (∀ j, ∃ ca ci : ℕ, physicalTileShape m (deg i) d k ca ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol (sample j)) →
      0 < H ∧ Fintype.card I = H*N^b ∧
      rank ≤ ⌊((N^b : ℕ) : ℝ)*H*((u:ℝ)^500)⁻¹⌋₊ ∧
      ∀ j, ∃ ca ci : ℕ, 0 < ca ∧ 0 < ci ∧ N^b ≤ ca*ci ∧
        logb 2 ((ca:ℝ)*ci*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^205 ∧
        1000*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 ca-2*logb 2 H ∧ u^1000 ≤ ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca digits rank cap budget tol (sample j) := by
  intro seq deg hm hdeg hr hlg k d hk hd ha initial hi
  filter_upwards [physicalStationDimensions hm hdeg hr hlg hk hd ha,
    n4PhysicalMinimumWidth (floor_scale hm hdeg hr hlg) k initial hi] with i dim fee
  intro m u
  refine ⟨dim.1, ?_⟩
  intro E target power K C S g direction Ξ F _ τ I _ _ letters H b N s hlocal
    ι hne digits cap budget tol sample rank hN hreg
  obtain ⟨_, _, hp, _⟩ := hreg (Classical.choice hne)
  obtain ⟨hh, _, _, hc, _⟩ := dim.2 hlocal hp
  refine ⟨hh, hc, ?_, ?_⟩
  · unfold rank
    rw [hc]
    exact fee (b := b) hh hN
  · intro j
    obtain ⟨ca, ci, ht, hx⟩ := hreg j
    obtain ⟨_, pa, pb, _, hv, vl, gap, lo⟩ := dim.2 hlocal ht
    exact ⟨ca, ci, pa, pb, hv, vl, gap, lo, hx⟩
