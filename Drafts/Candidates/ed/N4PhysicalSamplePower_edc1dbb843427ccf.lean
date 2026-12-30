import N4PhysicalSampleReceive
import Q484.MixedFull.NodePower

set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem Q484.CompareFull.n4PhysicalSamplePower :
open Q484.CompareFull Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare NumberField Q484.Stopping Q484.PositiveSection Q484.OneEquation Q484.Division Q484.Local Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Arch in
open scoped Matrix Classical NumberField in
∀ (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (k d p e₁ : ℕ) [Fact p.Prime] (E₀ K₀ C₀ accuracy : ℝ)
    (Vars : Type) [Fintype Vars] [DecidableEq Vars]
    (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (gridPower : ℕ) (b₀ cGrid : ℝ) (a : ℕ) (u T A C : ℝ)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)) (tangent : Matrix (Fin d) (Fin d) ℂ)
    (hmTop : Tendsto M atTop atTop) (hD : tangent.det ≠ 0)
    (hdet : ∀ z : Vars → ℂ, (matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) z)).det = 1),
    ∃ n : ℕ, ∀ᶠ i₀ in atTop, ∀
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀^k)))
    {E : Type} [Field E] (ι : L →+* E) (Γ : Vars → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
  LiftGrid L M D k d p e₁ n E₀ K₀ C₀ accuracy Vars origin tensor gridPower b₀ cGrid a u T A C i₀ matrix tangent S ι Γ v₀ →
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β] {K : Type}
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (hindex : S.index = m)
    (χ : G → G →* Kˣ) (hχ : Function.Injective χ)
    (hχmul : ∀ a c, χ (a*c) = χ a * χ c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1),
    let h₀ := fun i => algebraMap L K (origin i)
    ∀ (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (hval : ∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom (fun _ => χ) divisionQ divisionQ_bijective (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*(D i₀:ℝ)^(2*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (receiveField K p v₀ v)
    ∀ (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x))
    (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
    (hgrid : ∀ v ∈ places, ∀ a j, (grid v a j).natAbs ≤ m^gridPower)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    let point := fun v x => ρ v (Γ x)
    ∀ (hJ : 0 < J₀) (rowPerm : Ideal (𝓞 K) → Equiv.Perm G)
      (rawSample : Ω → Matrix I I (MvPolynomial Vars K)),
    let perm := fun v => Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) (rowPerm v)
    let raw := fun u => physicalize hJ (rawSample u)
    ∀ (Z : Ω → Matrix I I K) (proj trim : Matrix I I K)
    (hproj : ∀ r w, left r w = Z (r,w) * proj)
    (original : ∀ v, Ω → Matrix I I (Kv v)) (deleted : ℕ) (H cost : ℝ)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ ⌊scale*R^b₀⌋₊)
    (hu : ∀ v u, ((Z u).map (embed v) - original v u).rank ≤ deleted)
    (hnorm : ∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H)
    (arch : ∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial Vars K) : Matrix I I (MvPolynomial Vars K)) i j).coeff d)‖ ≤ (2:ℝ)^limit),
    let sample := fun (v : ↥places) u => ((waveShear (perm v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    let corrected : ↥places × Ω → Matrix I I (MvPolynomial Vars K) := fun s =>
      waveShear (perm s.1.val) (raw s.2) * (waveShear (perm s.1.val) trim).map (MvPolynomial.C : K →+* MvPolynomial Vars K)
    ∀ (ht : ∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * scale))
    (hc : ∀ v u i j, ‖(sample v u * (waveShear (perm v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H)
    (hcorrect : jointEnvelope (K := K) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost)
    (base extra : ℝ) (hsplit : K₀ = base + extra)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (ha : (2:ℝ)^30*a₀ ≤ base) (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card I)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)
    (hm : ℓ ≤ m^2)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => grid v a (i a)
      let M := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let A := (waveShear (perm v) (rawSample (r,u))).map (MvPolynomial.eval (fun a => (x a : K)))
      let point := fun z : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec z.toAdd))
      ∃ (b H bits : ℕ) (bad : Finset G) (region : Set (Fin d → ℝ)) (η : ℝ)
        (f : (Fin d → ℂ) → ℂ),
        2*d+b ≤ a₀ ∧
        retainedJets region η ℓ H bits J₀ (symbolDirections (M r.1)) f ∧
        bad.card * ⌊R⌋₊^31 ≤ b * Fintype.card G ∧
        (Fintype.card I:ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(scale*R^(max (E₀+3) accuracy + 4))) ∧
        (2*(m:ℝ)^2+1)^d * 2^H ≤ 2^(scale*R^C₀) ∧
        (∀ z ∉ bad, 3 * η ≤ Metric.infDist (point z) regionᶜ) ∧
        (∀ z ∉ bad, ∀ j : Fin d → ℕ, jetDegree j < J₀ →
          φ.toRingHom (physicalColumn hJ A z j) =
            holoMultiDeriv (symbolDirections (M r.1)) j f (fun a => (point z a : ℂ)) /
              ∏ a, ((j a).factorial : ℂ)))), False := by
  classical
  intro L _ _ _ M D k d p e₁ _ E₀ K₀ C₀ accuracy Vars _ _ origin tensor gridPower
    b₀ cGrid a u T A C matrix tangent hmTop hD hdet
  obtain ⟨n, hn⟩ := Q484.Mixed.divisionNodePower tensor matrix tangent hD hdet gridPower
  refine ⟨n, ?_⟩
  filter_upwards [hmTop.eventually hn] with i₀ hbound
  intro S E _ ι Γ v₀ _ _ recv
  intro m N β R J₀ slots G nz nb K _ _ _ _
    σ₀ hindex χ hχ hχmul idx U V hDM h₀ hsampled ζ hζ hroot hval
    B hB hB' hU hV left bad hbad hleft hjoint hsize scale sz places Kv embed hfield fw ρ hcompat
    grid hgrid hinj hZ I Ω limit point hJ rowPerm rawSample perm raw Z proj trim hproj
    original deleted H cost hH hlim hcost hd hu hnorm arch sample corrected ht hc hcorrect
    base extra hsplit ℓ a₀ a₁ hl hs hn₀ ha ha₁ hb hside hm node
  refine Q484.CompareFull.n4PhysicalSampleReceive L M D k d p e₁ n E₀ K₀ C₀ accuracy Vars
    origin tensor gridPower b₀ cGrid a u T A C i₀ matrix tangent S ι Γ v₀ recv
    (K := K) σ₀ hindex χ hχ hχmul idx U V hDM hsampled ζ hζ hroot hval
    (B := B) hB hB' hU hV left (bad := bad) hbad hleft hjoint hsize hfield fw ρ hcompat
    grid hgrid hinj hZ hJ rowPerm rawSample Z proj trim hproj original deleted H cost hH hlim hcost
    hd hu hnorm arch ht hc hcorrect base extra hsplit ℓ a₀ a₁ hl hs hn₀ ha ha₁ hb hside hm ?_
  intro v hv i φ x M₁
  obtain ⟨W,hWM,hh,hM,hW⟩ := hbound x (fun a => hgrid v hv a (i a))
  obtain ⟨g,boxes⟩ := node v hv i φ
  exact ⟨g,W,hWM,hh,hM,hW,boxes⟩
