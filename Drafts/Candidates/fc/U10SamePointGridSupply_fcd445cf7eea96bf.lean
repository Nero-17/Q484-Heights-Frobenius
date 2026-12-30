import Q484.MixedSlots.ThreeGridFixed
import U10SamePointUniformSample
namespace Q484.MixedSlots
open Q484.OneEquation
open Q484.CompareFull
open scoped Matrix
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
set_option linter.unusedVariables false in
theorem u10SamePointGridSupply (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (b₀ cGrid : ℝ) (a c₀ : ℕ) (u T A C : ℝ)
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (bound : ℕ) (himag : imag^2 = -1)
    (origin : (Fin k → Fin d) → L) (htop : Tendsto M atTop atTop)
    (hz : b₀ + 5 ≤ z) :
    ∀ᶠ i₀ in atTop, ∀
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)))
    (hD : 0 ≤ D i₀) (provide : ∀ result : Prop, (
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let slots := k*(⌈X m^3⌉₊*d)
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let W₀ := Fin k × β → JetIndex d J₀
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (hindex : S.index = m)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1),
    let h₀ := fun j => algebraMap L K (origin j)
    ∀ (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B b : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (hd₀ : ∀ j, (c₀:K)*h₀ j ∈ (integralClosure ℤ K).toSubring)
    (ha₀ : ∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T))),
    let S' := S.map (targetEquiv N (Equiv.refl (Fin k → Fin d))).toAddMonoidHom
    let P := allowedLabels β (S' : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ (movingDirection β h₀) ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∀ (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := Subtype P × ((T₁ × (Fin k × β → G)) × W₀)
    let scale := (m:ℝ)*(D i₀)^(2*exponent d k)
    let radius := smoothR m
    let sz := ⌊scale*radius^cGrid⌋₊+1
    ∀ (d₁ : ℕ)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (places : Finset (Ideal (𝓞 K)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, K →+* Kv v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (Kv v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 K)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation K x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    (w : ℝ) (hw₀ : (D i₀:ℝ)^(-exponent d k) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ))
    (hbase : radius ^ (-ηWeight) * (Module.finrank ℚ L : ℝ) ≤ 2)
    (poly : Ideal (𝓞 K) → Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (deg : ℕ) (htensor : ∀ j, (MvPolynomial.map (algebraMap L K) (tensor j)).totalDegree ≤ deg)
    (hbudget : (J + full.card*(m-1))*deg ≤ d₁)
    (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hdegree : (d₁:ℝ) ≤ scale * radius^b₀)
    (degree : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ d₁)
    (point : ∀ v, Vars → Kv v)
    {F : Type} [NormedField F] [Algebra L F]
    (Γp : Vars → F) (τ : ↥places → K →ₐ[L] F) (lift : ∀ v, Kv v →+* F)
    (hisom : ∀ v, Isometry (lift v))
    (hlift : ∀ v x, lift v (embed v x) = τ v x)
    (hpoint : ∀ v, lift v ∘ point v = Γp)
    (ht : ∀ j, MvPolynomial.eval₂Hom (algebraMap L F) Γp (tensor j) = algebraMap L F (origin j))
    (hlocal : ∀ v r w a b, ‖τ v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^u))
    (herror : ∀ v r w a b, ‖τ v (left r w a b) -
      MvPolynomial.eval₂Hom (τ v).toRingHom Γp (poly v.val r w a b)‖ ≤ (2:ℝ)^(-30*scale))
    (hpoly : ∀ v ∈ places, ∃ J' : Ideal (𝓞 K), J' ≠ ⊥ ∧
      normalizedLogNorm J' ≤ scale*radius^b₀*Real.log 2 ∧
      ∀ r w x y d, IdealClears J' ((poly v r w x y).coeff d))
    (harch : ∀ v ∈ places, ∀ (ψ : K →+* ℂ) r w x y d,
      ‖ψ ((poly v r w x y).coeff d)‖ ≤ (2:ℝ)^(scale*radius^b₀)),
    let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
    let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
    let left₁ := fun v (i : Vars → Fin sz) r w =>
      (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
    ∀ (hd₁ : ∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring)
    (ha₁ : ∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
    (hgrid : ∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^bound)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
      let φ := ψ.restrictScalars ℚ
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ),
        let x := fun a => grid v a (i a)
        let U := fun _ : Fin k =>
          (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
        let y := weightedSampleDirection φ tensor x U
        LocalModel (D i₀) E₀ (some accuracy) power K₀ C₀ g y
          φ.toRingHom q χ (h₁ v i) ζ (left₁ v i)), result) → result),
    GridSupply L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy b₀ cGrid a c₀ u T A C i₀
      S matrix tangent tensor bound := by
  filter_upwards [Q484.Mixed.u10SamePointUniformSample (Fintype.card Vars) M htop bound b₀ z hz]
    with i₀ sample
  intro S hD provide
  apply threeGridFixed L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy
    b₀ cGrid a c₀ u T A C i₀ S matrix tangent tensor bound himag
  intro result receive
  apply provide result
  intro m N β R J₀ J slots P₁ full W₀ nz nb G K _ _ _ _ _ _ _
    σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B b hB hB' hb hb' hU hV hd₀ ha₀ left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz d₁ hfield fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    hbase poly deg htensor hbudget grid hinj hdegree degree point F _ _ Γp τ lift
    hisom hlift hpoint ht hlocal herror hpoly harch tens h₁ left₁ hd₁ ha₁ hgrid node
  have hscale : 0 ≤ scale' := by
    change 0 ≤ (m:ℝ)*(D i₀)^(2*exponent d k)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hD _)
  obtain ⟨htrue, he, samples⟩ := sample (K := L) (L := K) (Vars := Vars)
    rfl places Kv embed point Γp τ lift tensor origin poly left d₁ scale'
    hscale hdegree hisom hlift hpoint ht herror hpoly degree harch
  have hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^u) := by
    intro v r w a b
    have eq := (hisom v).dist_eq (embed v (left r w a b)) 0
    rw [map_zero, dist_zero_right, dist_zero_right, hlift] at eq
    exact eq.ge.trans (hlocal v r w a b)
  refine receive σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    hB hB' hb hb' hU hV hd₀ ha₀ left hbad hleft den hne hlog hden hsize d₁ hfield fw
    places hnePlaces hs₁ Kv embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    hbase poly deg htensor hbudget grid hinj hdegree degree point hZ he htrue hd₁ ha₁ ?_ hgrid node
  intro v hv i
  obtain ⟨den', hne', cost, allNodes⟩ := samples v hv
  exact ⟨den', hne', cost, allNodes sz (grid v) (hgrid v hv) i⟩

end Q484.MixedSlots
