import Q484.QuantFull.IntegerPoly

namespace Q484.QuantTheta
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

open Filter Q484.Main Q484.Scales Q484.Quant

theorem n15BinaryIntegerPolyGrid :
open Q484.QuantTheta Q484.CompareFull Q484.OnePlaceFull Q484.Main Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Stopping in
open scoped Classical NumberField Matrix in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u₁ : ℕ} {E₁ : ℝ} {l₀ : ι → K}
    {seq : QuantitativeInput r u₁ E₁ l₀} {A C₁ β lam : ℝ}
    {stage M : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ}
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B) (himag : imag^2 = -1)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (a : ℕ) (u T A₀ C : ℝ) (hT : 49 ≤ T) (hu₀ : 45 ≤ u) (huz : u+3 ≤ z)
    (ιe : Fin d ≃ Letter ι) (j : ℕ),
    let k := Fintype.card ι * r
    let y := fun n => seq.powerStage A n (stage n)
    let prec := fun n => ⌈y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / lam)⌉₊
    let D := fun n => (prec n : ℝ)
    PaperScale M prec →
    ∀ (accuracy η : ℝ) (power : ℕ) (E₀ K₀ C₀ : ℝ) (bound : ℕ) (b cGrid : ℝ),
    (∀ᶠ n in atTop, stage n = j →
      let y := seq.powerStage A n
      let F := powerForms k τ U v C₁ (y (u₁-1)) y j
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      letterGridExcluded seq.θ B M D k (exponent d k) p e (z+1) (z+1) accuracy d
        (k*(k*(3*2^k))) power η E₀ z K₀ C₀ (fun i => (gridZ (M i))⁻¹)
        (Fintype.card ι) b cGrid n (integerTest seq B ιe τ U v A C₁ j n (M n) bound)) →
    (∀ᶠ i in atTop, ∀ test,
      Q484.QuantTheta.RawGrid seq.θ B M D k d p e power E₀ z K₀ C₀ accuracy
        (Fintype.card ι) b cGrid a (u+1) T A₀ C i test →
      MovingPoly seq B M D d p e power ιe E₀ z K₀ C₀ accuracy bound b cGrid a u T A₀ C i test) →
    ∀ᶠ n in atTop, stage n = j →
      let y := seq.powerStage A n
      let F := powerForms k τ U v C₁ (y (u₁-1)) y j
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
      MovingPoly seq B M D d p e power ιe E₀ z K₀ C₀ accuracy bound b cGrid a u T A₀ C n
        (integerTest seq B ιe τ U v A C₁ j n (M n) bound) := by
  intro ι K _ _ _ _ _ _ r u₁ E₁ l₀ seq A C₁ β lam stage M τ U v p
  intro B _ _ _ imag himag d hk hdim hpPrime e z hz a u T A₀ C hT hu₀ huz ιe j
  intro k y prec D hp accuracy η power E₀ K₀ C₀ bound b cGrid letters poly
  have hm := hp.m_top
  have hd : Tendsto D atTop atTop := tendsto_natCast_atTop_atTop.comp hp.D_top
  have expand := Q484.QuantTheta.expandedGridByTest seq.ht imag himag hm hd hp.log_R hp.log_D hk hdim
    (p:=p) (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (vcount:=Fintype.card ι) (b₀:=b) (cGrid:=cGrid) (η:=η) hz
  have cond := Q484.QuantTheta.conditionedGridByTest (θ:=seq.θ) (L:=B) hm hd hp.log_R hp.log_D hk hdim
    (p:=p) (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (vcount:=Fintype.card ι) (b₀:=b) (cGrid:=cGrid) a (u+1) 46 1 T
    (by norm_num; exact hT) (by linarith) (by linarith) hz
  have raw := Q484.QuantTheta.rawGridByTest (θ:=seq.θ) (L:=B) hm hd hp.log_R hp.log_D hk hdim
    (p:=p) (e₁:=e) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (vcount:=Fintype.card ι) (b₀:=b) (cGrid:=cGrid) a (u+1) T A₀ C hT (by linarith) (by linarith) hz
  filter_upwards [letters,expand,cond,raw,poly] with n h₁ h₂ h₃ h₄ h₅
  intro hn y F stable
  exact h₅ _ (h₄ _ (h₃ _ (h₂ _ (h₁ hn stable))))

end Q484.QuantTheta
