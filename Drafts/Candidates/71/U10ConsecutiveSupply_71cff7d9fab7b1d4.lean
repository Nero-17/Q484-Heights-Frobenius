import Q484.MixedSlots.ThreeGridConsecutive
import Q484.OneEquation.GridSupply
import Q484.Scales.Paper

namespace Q484.MixedSlots
open Q484.OneEquation Q484.CompareFull
open scoped Matrix
open Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics
open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open NumberField Q484.Stopping Q484.PositiveSection
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
set_option linter.unusedVariables false in
theorem u10ConsecutiveSupply :
    ∀ (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (imag : L)
        (M D : ℕ → ℕ) (k d p : ℕ) (c₁ : ℝ)
        {Vars : Type} [Fintype Vars] [DecidableEq Vars]
        (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L))
        (tangent : Matrix (Fin d) (Fin d) ℂ)
        (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
        (h : Fin d → ℂ), imag^2 = -1 → PaperScale M D →
        (∃ (c₀ e₁ : ℕ) (u T A C z : ℝ),
          0 < c₀ ∧ 45 ≤ u ∧ 49 ≤ T ∧ u+3 ≤ z ∧ 10*c₁ ≤ z ∧
          ∀ accuracy : ℝ, 0 < accuracy →
          ∃ (power : ℕ) (E₀ K₀ C₀ b₀ cGrid : ℝ),
          2*(2*(z+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b₀+2 ≤ cGrid ∧
          ∀ᶠ i₀ in atTop, ¬ p ∣ M i₀ →
            ∀ S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)), S.index = M i₀ →
              (∀ [NeZero (M i₀ ^ k)] [Fintype S],
                sampledBounds (fun x => ∏ i, h (x i)) (M i₀) k (M i₀ ^ k) S) →
              let a := k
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
              (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
              (h₀ : (Fin k → Fin d) → K) (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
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
              (point : ∀ v, Vars → Kv v)
              (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^u))
              (he : ∀ v r w a b, ‖embed v (left r w a b) -
                MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (poly v.val r w a b))‖ ≤
                (2:ℝ)^(-30*scale)),
              let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
              let h₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)) (tens j)
              let left₁ := fun (v : Ideal (𝓞 K)) (i : Vars → Fin sz) r w =>
                (poly v r w).map (MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)))
              ∀ (htrue : ∀ v j, MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (tens j)) =
                embed v (h₀ j))
              (hd₁ : ∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring)
              (ha₁ : ∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
              (hsample : ∀ v ∈ places, ∀ i, ∃ J' : Ideal (𝓞 K), J' ≠ ⊥ ∧
                normalizedLogNorm J' ≤ scale*radius^(z-1)*Real.log 2 ∧
                (∀ r w x y, IdealClears J' (left₁ v i r w x y)) ∧
                ∀ r w (τ : K →+* ℂ) x y, ‖τ (left₁ v i r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1)))
              (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
                let φ := ψ.restrictScalars ℚ
                ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ),
                  let x := fun a => ((i a).val : ℤ)
                  let U := fun _ : Fin k =>
                    (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ
                  let y := weightedSampleDirection φ tensor x U
                  LocalModel (D i₀ : ℝ) E₀ (some accuracy) power K₀ C₀ g y
                    φ.toRingHom q χ (h₁ v i) ζ (left₁ v i)), result) → result)) →
        ∃ (c₀ e₁ : ℕ) (ηWeight u T A C z : ℝ),
          0 < c₀ ∧ 0 ≤ ηWeight ∧ 45 ≤ u ∧ 49 ≤ T ∧ u+3 ≤ z ∧ 10*c₁ ≤ z ∧
          ∀ accuracy : ℝ, 0 < accuracy →
          ∃ (power : ℕ) (E₀ K₀ C₀ b₀ cGrid : ℝ) (bound : ℕ),
          2*(2*(z+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b₀+2 ≤ cGrid ∧
          ∀ᶠ i₀ in atTop, ¬ p ∣ M i₀ →
            ∀ S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)), S.index = M i₀ →
              (∀ [NeZero (M i₀ ^ k)] [Fintype S],
                sampledBounds (fun x => ∏ i, h (x i)) (M i₀) k (M i₀ ^ k) S) →
              GridSupply L imag M (fun r => (D r : ℝ)) k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy
                b₀ cGrid k c₀ u T A C i₀ S matrix tangent tensor bound
    := by
  intro L _ _ _ imag M D k d p c₁ Vars _ _ matrix tangent tensor h himag scale supply
  obtain ⟨c₀, e₁, u, T, A, C, z, hc, hu, hT, huz, hcz, grids⟩ := supply
  refine ⟨c₀, e₁, 1, u, T, A, C, z, hc, zero_le_one, hu, hT, huz, hcz, ?_⟩
  intro accuracy hpos
  obtain ⟨power, E₀, K₀, C₀, b₀, cGrid, hE, hC, hgrid, ready⟩ := grids accuracy hpos
  refine ⟨power, E₀, K₀, C₀, b₀, cGrid, 3, hE, hC, hgrid, ?_⟩
  filter_upwards [ready, threeGridConsecutive L imag M D k d p e₁ power E₀ z K₀ C₀
    1 accuracy b₀ cGrid k c₀ u T A C matrix tangent tensor himag scale zero_lt_one]
    with i₀ provide assemble
  intro hpp S hindex cond
  exact assemble S (provide hpp S hindex @cond)

end Q484.MixedSlots
