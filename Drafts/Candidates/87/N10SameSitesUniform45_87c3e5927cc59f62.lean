import Q484.SignedFull.SplitCommonPhysicalModels
import Q484.JointCrystal.ManyArithmeticPacking
import Q484.OnePlaceFull.Weight
import Q484.ExtensionsFull.Representatives
open Q484 Q484.TraceNext Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Spectral Real Q484.Signed Q484.OnePlaceFull Q484.JointCrystal
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
theorem Q484.JointCrystal.n10SameSitesUniform45 :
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
    40 ≤ u ∧ ∀ {E : ℝ} {power : ℕ} {loss Cside C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ} (t₀ : ℝ),
      Q484.CompareFull.Split.LocalizedLetters (deg i) E (some t₀) power loss Cside C S g direction τ I letters H b N s →
      ∀ {ι : Type} [Nonempty ι]
        (sample : ι → Matrix (sliceWords b s × sliceEndpoint H b N s) (sliceEndpoint H b N s) F),
      let rank := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial i)⌋₊
      let cap := (2:ℝ)^((m:ℝ)^12)
      let tol := (2:ℝ)^(-((m:ℝ)*(deg i)^(2*exponent d k)*smoothR m^t₀))
      let width := Fintype.card (sliceData H b N s)
      0 < width → ((b*s:ℕ):ℝ) + logb 2 width ≤ (u:ℝ)/2 →
      (∀ j (φ : F →ₐ[K] ℂ), ∃ ca ci : ℕ, physicalTileShape m (deg i) d k ca ci ∧
        RegisterModel (Fin H) (Fin ci) H b N s ca (m^11) rank cap cap tol
          ((sample j).map (φ.restrictScalars ℚ))) →
      ∃ copies rep : ℕ, 0 < copies ∧ 0 < rep ∧ 0 < H ∧
        logb 2 ((copies:ℝ)*rep*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^201 ∧
        7 + 600*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 copies-2*logb 2 H ∧
        (rank:ℝ)/((copies:ℝ)*rep*H) ≤ ((u:ℝ)^500)⁻¹ ∧
        Packing (b*s) width u copies rep H rank ∧ width ≤ 2^u ∧ copies*rep*H+rank ≤ 2^(2*u) ∧
        ∀ j, ∀ σ ∈ paired (fixedSet K F), RegisterModel (Fin H) (Fin rep) H b N s copies
          (m^11) rank cap cap tol ((sample j).map σ) := by
  intro seq deg hm hdeg hr hlg k d hk hd ha initial hi
  filter_upwards [splitCommonPhysicalModels hm hdeg hr hlg hk hd ha initial hi,
    hm.eventually (eventually_ge_atTop 1)] with i dim hm₁
  refine ⟨dim.1, ?_⟩
  intro E power loss Cside C S g direction Ξ F K _ _ _ _ _ _ _ τ I _ _ letters H b N s t₀ loc
    ι _ sample rank cap tol width hwidth geometry model
  letI : Nonempty (F →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  have hc : 2 / (2:ℝ)^((seq i)^11) ≤ cap := by
    refine (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans ?_
    unfold cap
    have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (one_le_pow₀ (show (1:ℝ) ≤ seq i by exact_mod_cast hm₁) (n:=12))
    simpa only [Real.rpow_one] using h'
  obtain ⟨copies,rep,pa,pr,ph,hvol,hgap,hrank,reg⟩ := dim.2 loc
    (fun j : ι × (F →ₐ[K] ℂ) => (sample j.1).map (j.2.restrictScalars ℚ))
    hc (show 0 ≤ cap by unfold cap; positivity) (tol := tol) (fun j => model j.1 j.2)
  obtain ⟨pack,hw,hι⟩ := many_arithmetic_packing pa pr ph hwidth
    (le_trans (by decide : 2 ≤ 40) dim.1) geometry hvol hgap hrank
  refine ⟨copies,rep,pa,pr,ph,hvol,hgap,hrank,pack,hw,hι,?_⟩
  intro j σ hσ
  refine represented_register (fixedSet K F) (sample j) ?_ σ ((mem_paired _ _).mp hσ)
  intro ψ hψ
  obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hψ
  exact reg (j,φ)
