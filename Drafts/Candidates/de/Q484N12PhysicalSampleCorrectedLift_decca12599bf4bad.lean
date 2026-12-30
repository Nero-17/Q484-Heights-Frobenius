import U10CutWitness
import U10BoxZNorm
import Q484N12CorrectedBoxesOfRaw

set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem Q484.OneEquation.n12PhysicalSampleCorrectedLift :
open Q484.CompareFull Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare NumberField Q484.Stopping Q484.PositiveSection Q484.OneEquation Q484.Division Q484.Local Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Arch in
open scoped Matrix Classical NumberField in
∀ (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {K : Type} [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (Vars : Type) [Fintype Vars] [DecidableEq Vars] (k d m n sz : ℕ) [NeZero (m^k)]
    (E₀ K₀ C₀ accuracy scale : ℝ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)) (tangent : Matrix (Fin d) (Fin d) ℂ)
    (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ),
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let G := Multiplicative (Fin d → ZMod N)
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    ∀ (hJ : 0 < J₀) (p : Ideal (𝓞 K) → Equiv.Perm G)
      (sample : Ω → Matrix I I (MvPolynomial Vars K)),
    let perm := fun v => Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) (p v)
    let raw := fun u => physicalize hJ (sample u)
    ∀ (proj trim : Matrix I I K) (deleted : ℕ)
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
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (V : Fin k → Matrix (Fin d) (Fin d) ℂ),
      (∀ t, V t * M t = 1) ∧
      (∀ j, ‖algebraMap L ℂ (MvPolynomial.eval (fun a => (x a : L)) (tensor j))‖ ≤ (m:ℝ)^n) ∧
      (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^n) ∧ (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^n) ∧
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let A := (waveShear (perm v) (sample (r,u))).map (MvPolynomial.eval (fun a => (x a : K)))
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
              ∏ a, ((j a).factorial : ℂ)))), 
    ∀ (lift : Ideal (𝓞 K) → Ω → Matrix I I K),
    let poly := fun v r w => rightGrid (perm v) (raw (r,w)) trim (lift v (r,w))
    ∀ (hrank : ∀ v ∈ places, ∀ (u : Ω) (x : Vars → K) (σ : K →+* ℂ),
      (((poly v u.1 u.2).map (MvPolynomial.eval x)).map σ -
        ((waveShear (perm v) (raw u)).map (MvPolynomial.eval x)).map σ).rank ≤
        deleted + (1 - proj).rank + 2 * (1 - trim).rank),
    ∀ v ∈ places, ∀ (i : Vars → Fin sz) (ψ : K →ₐ[L] ℂ),
      let x := fun a => grid v a (i a)
      let M₁ := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      let I₀ := JetIndex d J₀ × (Fin d → Fin N)
      let left₁ := fun (r : Fin k × β) (w : BoundedFrequency d m) =>
        (poly v r w).map (MvPolynomial.eval (fun a => (x a : K)))
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (W : Fin k → Matrix (Fin d) (Fin d) ℂ)
        (Cell : Type) (cell : Fin k × β → I₀ → Cell) (side : ℕ),
        (∀ t, W t * M₁ t = 1) ∧
        (∀ j, ‖algebraMap L ℂ (MvPolynomial.eval (fun a => (x a : L)) (tensor j))‖ ≤ (m:ℝ)^n) ∧
        (∀ t i j, ‖M₁ t i j‖ ≤ (m:ℝ)^n) ∧ (∀ t i j, ‖W t i j‖ ≤ (m:ℝ)^n) ∧
        0 < side ∧
        (∀ r x y, cell r x = cell r y → ∀ j,
          (Q484.Arch.frequency (N := N) (fun i : JetIndex d J₀ => i.val) x j -
           Q484.Arch.frequency (N := N) (fun i : JetIndex d J₀ => i.val) y j).natAbs ≤ side) ∧
        (side : ℝ) ≤ scale*R^C₀ ∧
        (∀ r w,
          let basis := signedColumns J₀ (fun x : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec x.toAdd)))
            (symbolDirections (M₁ r.1)) (Q484.Arch.frequency (N := N) (fun i : JetIndex d J₀ => i.val))
          ∃ (inv : Matrix I₀ I ℂ) (err : Matrix I I ℂ) (B Z : Matrix I₀ I₀ ℂ),
            inv * basis = 1 ∧
            inv * ((left₁ r w).map ψ.toRingHom - err) * basis = B + Z ∧
            (∀ x y, cell r x ≠ cell r y → B x y = 0) ∧
            (Z.rank : ℝ) ≤ K₀*(R^30)⁻¹*Fintype.card I ∧
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*R^(max (E₀+3) accuracy + 4))) ∧
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(scale*R^C₀)) := by
  classical
  intro L _ _ _ K _ _ _ _ Vars _ _ k d m n sz _ E₀ K₀ C₀ accuracy scale
  intro tensor matrix tangent places grid N β R J₀ G I Ω hJ p sample perm raw
  intro proj trim deleted base extra hsplit ℓ a₀ a₁ hl hs hn ha ha₁ hb hside hm node
  refine Q484.OneEquation.n12CorrectedBoxesOfRaw L (K := K) Vars k d m n sz
    E₀ K₀ C₀ accuracy scale tensor matrix tangent places grid perm raw proj trim deleted
    base extra hsplit ℓ a₀ a₁ hl hs hn ha ha₁ hb hside ?_
  intro v hv i φ x M left I₀
  obtain ⟨g,V,hVM,hh,hM,hV,boxes⟩ := node v hv i φ
  refine ⟨g,V,hVM,hh,hM,hV,?_⟩
  intro r u basis
  obtain ⟨b,H,bits,bad,region,η,f,hbudget,hjet,hbad,hε,hW,hpoint,hgood⟩ := boxes r u
  have hr : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hs
  obtain ⟨inv,err,B,Z,hinv,_,_,heq,_,hdiag,hZ,herr,hB,_⟩ :=
    Q484.Mixed.u10CutWitness (m := m) (b := b) (H := H) (bits := bits)
      (@Q484.Mixed.u10BoxZNorm) (p v) (fun a => (x a : K)) φ.toRingHom g
      (M r.1) (V r.1) (hVM r.1) hl hr hn hm hJ (sample (r,u)) bad f
      hjet hbad hε hW hpoint hgood
  exact ⟨inv,err,B,Z,hinv,heq,hdiag,hZ.trans (Nat.mul_le_mul_right _ hbudget),herr,hB⟩
