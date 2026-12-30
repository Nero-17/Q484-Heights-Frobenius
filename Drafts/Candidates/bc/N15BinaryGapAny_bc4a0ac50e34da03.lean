import Q484.QuantFull.GapAny
open Q484.QuantTheta Q484.CompareFull Q484.OnePlaceFull Q484.Main Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Stopping Q484.OneEquation Q484.Division NumberField
open scoped Matrix Classical NumberField

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
theorem Q484.Quant.n15BinaryGapAny :
open Q484.QuantTheta Q484.CompareFull Q484.OnePlaceFull Q484.Main Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.Stopping Q484.OneEquation Q484.Division NumberField in
open scoped Matrix Classical NumberField in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u₁ : ℕ} {E₁ : ℝ} {l₀ : ι → K}
    (seq : QuantitativeInput r u₁ E₁ l₀) (M stage : ℕ → ℕ) (j : ℕ) (A C₁ β L : ℝ)
    (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ) (hτ : τ ≠ 0) (hu : U.det ≠ 0)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (p : ℕ)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (z u T C accuracy : ℝ)
    (ιe : Fin d ≃ Letter ι)
    (v₀ : Ideal (𝓞 B)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (W : Finset ℕ) (L' : ℕ → Type) [∀ n, Field (L' n)] [∀ n, NumberField (L' n)]
    [∀ n, Algebra B (L' n)] [∀ n, FiniteDimensional B (L' n)]
    (point : ∀ n v, ι → receiveField (L' n) p v₀ v)
    (lift : ∀ n v, receiveField (L' n) p v₀ v →+* K)
    (isom : ∀ n v x, ‖lift n v x‖ = ‖x‖) (hp : ∀ n v i, lift n v (point n v i) = l₀ i)
    (hdisc : ∀ᶠ n in atTop, (Module.finrank ℚ (L' n):ℝ) + Q484.Division.rootDiscr (L' n) ≤
      divisionBoundConstant B W * ((M n ^ (Fintype.card ι * r) : ℕ):ℝ)^(e+1))
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F),
    let k := Fintype.card ι * r
    let y := fun n => seq.powerStage A n (stage n)
    let D := fun n => ⌈y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / L)⌉₊
    ∀ (scale : PaperScale M D) (power : ℕ) (E₀ K₀ C₀ b cGrid : ℝ),
    43 ≤ b → b+5 ≤ z →
    ∀ᶠ n in atTop, stage n = j →
      MovingPoly seq B M (fun i => (D i:ℝ)) d p (k*(e+1)+1) power ιe E₀ z K₀ C₀ accuracy 3 b cGrid k u T 1 C n
        (integerTest seq B ιe τ U v A C₁ j n (M n) 3) →
      GraphBudget seq τ U v A C₁ j n (M n) ιe (fun g => g) →
      AnyReceive seq B M D d p power ιe E₀ z K₀ C₀ accuracy 3 b cGrid u T C n
        (L' n) v₀ (point n) τ U v := by
  intro ι K _ _ _ _ _ _ r u₁ E₁ l₀ seq M stage j A C₁ β L τ U v hτ hu B _ _ _ p d hk hdim _
  intro e z u T C accuracy ιe v₀ _ _ W L' _ _ _ _ point lift isom hp hdisc ball
  intro k y D scale power E₀ K₀ C₀ b cGrid hb₀ hzb
  obtain ⟨V,B₀,hinv,hB,hU,hV⟩ := movingInverse ιe hτ hu v
  filter_upwards [movingReceive_of_poly seq scale hk hdim B ιe 3 hb₀ hzb (p:=p) v₀,
    movingFieldBound B W k e scale.m_top, hdisc,
    (tendsto_natCast_atTop_atTop.comp scale.m_top).eventually (eventually_ge_atTop B₀)]
    with n move field disc hB'
  intro _ poly budget
  have hm : MovingReceive seq B M D d p (k*(e+1)+1) power ιe E₀ z K₀ C₀ accuracy 3 b cGrid k u T 1 C n (L' n) v₀ (point n)
      (integerTest seq B ιe τ U v A C₁ j n (M n) 3) := move (e₁:=k*(e+1)+1) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (cGrid:=cGrid) (a:=k) (u:=u) (T:=T) (A:=1) (C:=C)
    (test:=integerTest seq B ιe τ U v A C₁ j n (M n) 3)
    (L' n) (point n) (lift n) (isom n) (hp n) (field _ disc) (ball _) poly
  unfold AnyReceive
  intro k₁ m₁ N₁ β₁ R₁ J₁ slots₁ U₁ nz nb G grp fin dec σ₀
  exact anyReceive_of_moving seq B (power:=power) (E₀:=E₀) (z:=z) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (bound:=3) (b₀:=b) (cGrid:=cGrid) (u:=u) (T:=T) (C:=C) (M:=M) (D:=D) (i₀:=n) (e₁:=k*(e+1)+1) ιe (L' n) v₀ (point n) τ U v A C₁ j
    budget V hB hB' hinv hU hV hm σ₀
