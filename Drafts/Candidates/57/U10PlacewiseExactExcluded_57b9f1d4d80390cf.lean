import Q484.MixedSlots.ThreeGridRetain
import U10UniformCharacterAllNodes
import Q484.MixedSlots.ThreeGridFixed
import Q484.Scales.Absorption
import Q484.CompareFull.ReceivePoint
import Q484.Scales.LogScale
import Q484.OneEquation.GridSupply
import Q484.MixedSlots.ThreeGridRepresentatives
import Q484.CompareFull.PolyGrid
import Q484.CompareFull.WeightedImage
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
open Q484.Mixed
set_option linter.unusedVariables false in
theorem u10PlacewiseExactExcluded
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (imag : L) (himag : imag^2 = -1)
    (M D : ℕ → ℕ) (scale : PaperScale M D) (k d p e₁ : ℕ) [Fact p.Prime]
    (hk : 2 ≤ k) (hdim : 0 < d) (z ηWeight : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (hη : 0 ≤ ηWeight) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+3 ≤ z)
    (hzc : 10*((2*(k+65):ℕ):ℝ) ≤ z)
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
    (tangent : Matrix (Fin d) (Fin d) ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (origin : (Fin k → Fin d) → L) (h : (Fin k → Fin d) → ℂ)
    (grids : ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (power : ℕ) (E₀ K₀ C₀ b₀ cGrid : ℝ),
      2*(2*(z+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b₀+2 ≤ cGrid ∧
    (∀ᶠ i₀ in atTop, ∀ S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)),
    ( ∀ result : Prop, (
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
    ∀ (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m k N S)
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
    (poly : Ideal (𝓞 K) → Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (deg : ℕ) (htensor : ∀ j, (MvPolynomial.map (algebraMap L K) (tensor j)).totalDegree ≤ deg)
    (hbudget : (J + full.card*(m-1))*deg ≤ d₁)
    (hdegree : (d₁:ℝ) ≤ scale * radius^b₀)
    (degree : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ d₁)
    {E : Type} [Field E] (baseHom : L →+* E) (Γ : Vars → E) (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (baseHom x) = embed v (algebraMap L K x))
    (hΓ : ∀ j, MvPolynomial.eval₂Hom baseHom Γ (tensor j) = baseHom (origin j))
    (hpoly : ∀ v ∈ places, ∃ J' : Ideal (𝓞 K), J' ≠ ⊥ ∧
      normalizedLogNorm J' ≤ scale*radius^b₀*Real.log 2 ∧
      ∀ r w x y d, IdealClears J' ((poly v r w x y).coeff d))
    (harch : ∀ v ∈ places, ∀ (ψ : K →+* ℂ) r w x y d,
      ‖ψ ((poly v r w x y).coeff d)‖ ≤ (2:ℝ)^(scale*radius^b₀))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^u))
    (he : ∀ v r w a b, ‖embed v (left r w a b) -
      MvPolynomial.eval (fun a => ρ v (Γ a)) (MvPolynomial.map (embed v) (poly v.val r w a b))‖ ≤
      (2:ℝ)^(-30*scale)),
    let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
    let h₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)) (tens j)
    let left₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) r w =>
      (poly v r w).map (MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)))
    ∀ (hd₁ : ∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring)
    (ha₁ : ∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
      let φ := ψ.restrictScalars ℚ
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ),
        let x := fun a => ((i a).val : ℤ)
        let U := fun _ : Fin k =>
          (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
        let y := weightedSampleDirection φ tensor x U
        LocalModel (D i₀ : ℝ) E₀ (some accuracy) power K₀ C₀ g y
          φ.toRingHom q χ (h₁ v i) ζ (left₁ v i)), result) → result) →
    GridSupply L imag M (fun i => (D i : ℝ)) k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy b₀ cGrid k c₀ u T A C i₀
      S matrix tangent tensor 2) ∧
    (∀ t : ℝ, ∃ᶠ i₀ in atTop, ¬ p ∣ M i₀ ∧
      ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)), S.index = M i₀ ∧
        (∀ [NeZero (M i₀ ^ k)] [Fintype S], sampledBounds h (M i₀) k (M i₀ ^ k) S) ∧
        GridTest k matrix (algebraMap L ℂ) tangent tensor (M i₀) (D i₀) 2 t S ∧
    ( ∀ result : Prop, (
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
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β] {K : Type}
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1),
    (∀ (ch : G → G →* Kˣ), Function.Injective ch →
      (∀ a b, ch (a*b) = ch a * ch b) →
      (∀ a y, (ch a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) →
    let χ := fun _ : Fin k × β => ch
    let q : Fin k × β → G → Fin d → ZMod N := divisionQ
    ∀ (hq : ∀ r, Function.Bijective (q r)),
    (∀
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1),
    let h₀ := fun j => algebraMap L K (origin j)
    ∀ (hdir : globalFullTransform U (fun j => σ₀ (h₀ j)) = h)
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
    (poly : Ideal (𝓞 K) → Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (deg : ℕ) (htensor : ∀ j, (MvPolynomial.map (algebraMap L K) (tensor j)).totalDegree ≤ deg)
    (hbudget : (J + full.card*(m-1))*deg ≤ d₁)
    (hdegree : (d₁:ℝ) ≤ scale * radius^b₀)
    (degree : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ d₁)
    {E : Type} [Field E] (baseHom : L →+* E) (Γ : Vars → E) (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (baseHom x) = embed v (algebraMap L K x))
    (hΓ : ∀ j, MvPolynomial.eval₂Hom baseHom Γ (tensor j) = baseHom (origin j))
    (hpoly : ∀ v ∈ places, ∃ J' : Ideal (𝓞 K), J' ≠ ⊥ ∧
      normalizedLogNorm J' ≤ scale*radius^b₀*Real.log 2 ∧
      ∀ r w x y d, IdealClears J' ((poly v r w x y).coeff d))
    (harch : ∀ v ∈ places, ∀ (ψ : K →+* ℂ) r w x y d,
      ‖ψ ((poly v r w x y).coeff d)‖ ≤ (2:ℝ)^(scale*radius^b₀))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^u))
    (he : ∀ v r w a b, ‖embed v (left r w a b) -
      MvPolynomial.eval (fun a => ρ v (Γ a)) (MvPolynomial.map (embed v) (poly v.val r w a b))‖ ≤
      (2:ℝ)^(-30*scale)),
    let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
    let h₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)) (tens j)
    let left₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) r w =>
      (poly v r w).map (MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)))
    ∀ (hd₁ : ∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring)
    (ha₁ : ∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
      let φ := ψ.restrictScalars ℚ
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ),
        let x := fun a => ((i a).val : ℤ)
        let U := fun _ : Fin k =>
          (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
        ArbitraryData (m := m) (k := k) (d := d) (D i₀ : ℝ) E₀ (some accuracy)
          power K₀ C₀ g φ tensor x (poly v) U), result) → result) → result) → result))) : False := by
  obtain ⟨accuracy,hpos,applyGrid⟩ := threeGridRetain L imag himag scale hk hdim p e₁ z hz
    targets data ext flux seed ηWeight hη c₀ hc₀ u T A C hT hu huz
  obtain ⟨power,E₀,K₀,C₀,b₀,cGrid,hE,hC,hgrid,supply,actual⟩ := grids accuracy hpos
  have ready : ∀ t : ℝ, ∃ᶠ i₀ in atTop, ¬ p ∣ M i₀ ∧
      ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)), S.index = M i₀ ∧
        (∀ [NeZero (M i₀ ^ k)] [Fintype S], sampledBounds h (M i₀) k (M i₀ ^ k) S) ∧
        GridTest k matrix (algebraMap L ℂ) tangent tensor (M i₀) (D i₀) 2 t S ∧
    GridSupply L imag M (fun i => (D i : ℝ)) k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy b₀ cGrid k c₀ u T A C i₀
      S matrix tangent tensor 2 := by
    intro t
    apply ((actual t).and_eventually supply).mono
    rintro i₀ ⟨⟨hp,S,hindex,cond,test,produce⟩,hs⟩
    refine ⟨hp,S,hindex,@cond,test,hs S ?_⟩
    intro result receive
    apply produce result
    intro m N β R J₀ J slots P₁ full W₀ G nz nb K _ _ _ _ σ₀ ζ hζ hroot provide
    obtain ⟨ch,hinj,hmul,hval,hbij,hadd,model⟩ :=
      Q484.Mixed.u10UniformCharacterAllNodes (F := K) (k := k) (d := d) (m := m)
        σ₀.toRingHom ζ hζ hroot
    apply provide ch hinj hmul hval hbij
    intro index U V hDM h₀ hdir B b hB hB' hb hb' hU hV hd₀ ha₀ left bad hbad hleft
      S' P T₁ right single den hne hlog hden hsize I scale' radius sz d₁ hfield fw places hnePlaces
      hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
      poly deg htensor hbudget hdegree degree E _ baseHom Γ ρ hcompat hΓ hpoly harch hZ he
      tens h₁ left₁ hd₁ ha₁ node
    have hsamp : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m k N S := by
      rw [hdir]
      exact cond
    refine receive σ₀ hindex divisionQ hbij (fun _ => ch) (fun _ => hinj) hadd (fun _ => hmul)
      index U V hDM hsamp ζ hζ hroot hB hB' hb hb' hU hV hd₀ ha₀ left hbad hleft
      den hne hlog hden hsize d₁ hfield fw places hnePlaces hs₁ Kv embed hdense prime
      hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀ poly deg htensor hbudget
      hdegree degree baseHom Γ ρ hcompat hΓ hpoly harch hZ he hd₁ ha₁ ?_
    intro v hv i ψ
    obtain ⟨g,hg⟩ := node v hv i ψ
    exact ⟨g,model (D i₀ : ℝ) E₀ (some accuracy) power K₀ C₀ g (ψ.restrictScalars ℚ)
      tensor (fun a => ((i a).val : ℤ)) (poly v) _ hg⟩
  have often := applyGrid power E₀ ((2*(k+65):ℕ):ℝ) K₀ C₀ hE le_rfl hzc hC
    Vars matrix tangent tensor h b₀ cGrid hgrid 2
    (fun r S => GridSupply L imag M (fun i => (D i : ℝ)) k d p e₁ power E₀ z K₀ C₀
      ηWeight accuracy b₀ cGrid k c₀ u T A C r S matrix tangent tensor 2) ready
  obtain ⟨r,_,S,_,_,excluded,yes⟩ := often.exists
  exact GridSupply.exclude L imag M (fun i => (D i : ℝ)) k d p e₁ power E₀ z K₀ C₀
    ηWeight accuracy b₀ cGrid k c₀ u T A C r S matrix tangent tensor 2 yes @excluded

end Q484.MixedSlots
