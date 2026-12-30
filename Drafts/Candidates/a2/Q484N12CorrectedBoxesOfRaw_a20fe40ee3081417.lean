import Q484.CompareFull.DivisionGrid
import Q484N12WaveShearBoxUpdate

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Arch Q484.Mixed Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales Q484.FourierCut
theorem Q484.OneEquation.n12CorrectedBoxesOfRaw :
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
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial Vars K))
    (proj trim : Matrix I I K) (deleted : ℕ)
    (base extra : ℝ) (hsplit : K₀ = base + extra)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (ha : (2:ℝ)^30*a₀ ≤ base) (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card I)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => grid v a (i a)
      let M := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix I I K := fun r w => (waveShear (perm v) (raw (r,w))).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin N)
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (V : Fin k → Matrix (Fin d) (Fin d) ℂ),
      (∀ t, V t * M t = 1) ∧
      (∀ j, ‖algebraMap L ℂ (MvPolynomial.eval (fun a => (x a : L)) (tensor j))‖ ≤ (m:ℝ)^n) ∧
      (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^n) ∧ (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^n) ∧
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ I ℂ) (err : Matrix I I ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox ℓ ⌊smoothR m⌋₊ x ≠ frequencyBox ℓ ⌊smoothR m⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊smoothR m⌋₊^31 ≤ a₀ * Fintype.card I ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(scale*(smoothR m)^(max (E₀+3) accuracy + 4))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(scale*(smoothR m)^C₀))),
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
          let basis := signedColumns J₀ (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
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
  intro tensor matrix tangent places grid N β R J₀ G I Ω
  intro perm raw proj trim deleted base extra hsplit ℓ a₀ a₁ hl hs hn ha ha₁ hb hside node
  intro lift poly hrank v hv i ψ x M₁ I₀ left₁
  obtain ⟨g,W,hWM,hh,hM,hW,boxes⟩ := node v hv i ψ
  have hr : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hs
  refine ⟨g,W,JetIndex d J₀ × (Fin d → ℕ),fun _ => frequencyBox ℓ ⌊R⌋₊,
    3 * (ℓ * ⌊R⌋₊ ^ 40),hWM,hh,hM,hW,by positivity,?_,hside,?_⟩
  · intro r y z hyz j
    have he := congrArg Prod.fst hyz
    change y.1 = z.1 at he
    have hax : axisLabel ℓ ⌊R⌋₊ (y.2 j) = axisLabel ℓ ⌊R⌋₊ (z.2 j) :=
      congrFun (congrArg Prod.snd hyz) j
    have ha' := (axis_partition hl hr hn).2.1 _ _ hax
    have hb' := (axis_partition hl hr hn).2.1 _ _ hax.symm
    unfold Q484.Arch.frequency
    rw [he]
    omega
  · intro r w basis
    obtain ⟨inv,err,B,Z,hinv,he,hdiag,hZ,herr,hB⟩ := boxes r w
    have hd := hrank v hv (r,w) (fun a => (x a : K)) ψ.toRingHom
    obtain ⟨eq,budget⟩ := n12WaveShearBoxUpdate
      (((Q484.Local.waveShear (perm v) (raw (r,w))).map
        (MvPolynomial.eval (fun a => (x a : K)))).map ψ.toRingHom)
      ((left₁ r w).map ψ.toRingHom) err basis inv B Z R a₀ a₁ _ he hZ hd hb
    have hk : (2:ℝ)^30 * ((a₀+a₁ : ℕ) : ℝ) ≤ K₀ := by
      rw [Nat.cast_add,mul_add,hsplit]
      exact add_le_add ha ha₁
    exact ⟨inv,err,B,_,hinv,eq,hdiag,box_rank_decay hs budget hk,herr,hB⟩
