import Q484.MixedFull.DivisionSampleBox
import Q484.MixedFull.DivisionInverse

open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem Q484.Mixed.u10CutWitness :
    ∀ {d J N m L R H bits b : ℕ} {F Vars : Type} [Field F] [NeZero N]
    (price : ∀ {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
    (B Z : Matrix I I ℂ) (U V H ε W : ℝ),
    0 ≤ U → 0 ≤ V → 0 ≤ H → 0 ≤ ε → 0 ≤ W →
    inv * (A - err) * basis = B + Z →
    (∀ i x, ‖inv i x‖ ≤ U) →
    (∀ x j, ‖basis x j‖ ≤ V) →
    (∀ x y, ‖A x y‖ ≤ H) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
      (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (H + ε) * V + W)),
    let G := Multiplicative (Fin d → ZMod N)
    let X := Q484.Smooth.JetIndex d J × G
    let I := Q484.Smooth.JetIndex d J × (Fin d → Fin N)
    ∀ (p : Equiv.Perm G) (x : Vars → F) (τ : F →+* ℂ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (hJ : 0 < J) (raw : Matrix X X (MvPolynomial Vars F))
    (bad : Finset G) {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ)
    (hjet : Q484.FourierCut.retainedJets Ω η L H bits J (Q484.FourierCut.symbolDirections M) f)
    (hb : bad.card * R^31 ≤ b * Fintype.card G)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    ,
    let perm := Equiv.prodCongr (Equiv.refl (Q484.Smooth.JetIndex d J)) p
    let A := (Q484.Local.waveShear perm raw).map (MvPolynomial.eval x)
    let point := fun x : G => Q484.FourierCut.gridPoint (Q484.Mixed.residuePoint (g.val.mulVec x.toAdd))
    let v := Q484.FourierCut.symbolDirections M
    let basis := Q484.ChartPhysical.signedColumns J point v (Q484.Arch.frequency (N := N) (fun i : Q484.Smooth.JetIndex d J => i.val))
    let actual := ((Q484.Local.waveShear perm (Q484.Mixed.physicalize hJ raw)).map (MvPolynomial.eval x)).map τ
    (∀ x ∉ bad, 3 * η ≤ Metric.infDist (point x) Ωᶜ) →
    (∀ x ∉ bad, ∀ i : Fin d → ℕ, Q484.Smooth.jetDegree i < J →
      τ (Q484.Mixed.physicalColumn hJ A x i) = Q484.FourierCut.holoMultiDeriv v i f (fun j => (point x j : ℂ)) /
        ∏ j, ((i j).factorial : ℂ)) →
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧
      basis * inv = 1 ∧
      (∀ ref : Matrix I X ℂ, ref * basis = 1 → ref = inv) ∧
      inv * (actual - err) * basis = B + Z ∧
      Z = inv * (actual - err) * basis - B ∧
      (∀ x y, Q484.Arch.frequencyBox L R x ≠ Q484.Arch.frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+b) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W ∧
      ∀ U T Amax : ℝ, 0 ≤ U → 0 ≤ T → 0 ≤ Amax →
        (∀ i y, ‖inv i y‖ ≤ U) →
        (∀ y j, ‖basis y j‖ ≤ T) →
        (∀ y z, ‖actual y z‖ ≤ Amax) →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
          (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (Amax + ε) * T + W) := by
  intro d J N m L R H bits b F Vars _ _ price G X I
  intro p x τ g M V hVM hl hr hn hm hJ raw bad Ω η ε W f hjet hb hε hW
  intro perm A point v basis actual hpoint hgood
  obtain ⟨inv, err, B, Z, hinv, cut, diag, rank, small, bound⟩ :=
    Q484.Mixed.division_sample_box p x τ g M V hVM hl hr hn hm hJ raw bad f
      hjet hb hε hW hpoint hgood
  obtain ⟨right, _, hright⟩ := Q484.Mixed.divisionInverse J g M V hVM
  change basis * right = 1 at hright
  change inv * basis = 1 at hinv
  have unique (ref : Matrix I X ℂ) (href : ref * basis = 1) : ref = right := by
    calc
      ref = ref * (basis * right) := by rw [hright, Matrix.mul_one]
      _ = right := by rw [← Matrix.mul_assoc, href, Matrix.one_mul]
  have hi := unique inv hinv
  refine ⟨inv, err, B, Z, hinv, ?_, ?_, cut, ?_, diag, rank, small, bound, ?_⟩
  · rw [hi, hright]
  · exact fun ref href => (unique ref href).trans hi.symm
  · rw [cut, add_sub_cancel_left]
  · intro U T Amax hu ht ha hiu hbt ham
    exact price inv basis actual err B Z U T Amax ε W hu ht ha
      ((norm_nonneg _).trans small) ((norm_nonneg _).trans bound)
      cut hiu hbt ham small bound
