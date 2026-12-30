import U10CutWitness
import U10InverseSample
import U10BoxZNorm

open Q484.Mixed
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.Mixed.n12PhysicalRawCutPrice :
∀ {d J N m L R H bits b : ℕ} {F Vars : Type} [Field F] [NeZero N],
    let G := Multiplicative (Fin d → ZMod N)
    let X := Q484.Smooth.JetIndex d J × G
    let I := Q484.Smooth.JetIndex d J × (Fin d → Fin N)
    ∀ (p : Equiv.Perm G) (x : Vars → F) (τ : F →+* ℂ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (n : ℕ) (hm₁ : 1 ≤ m)
    (hM : ∀ i j, ‖M i j‖ ≤ (m:ℝ)^n) (hV : ∀ i j, ‖V i j‖ ≤ (m:ℝ)^n)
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
      let U := Q484.Smooth.simplexLoss d J ((m:ℝ)^n)
      let T := Real.exp ((J:ℝ) * Real.log (1 + (d:ℝ) * ((m:ℝ)^n * ((N:ℝ) + (N:ℝ) * J))))
      (∀ i y, ‖inv i y‖ ≤ U) ∧
      (∀ y j, ‖basis y j‖ ≤ T) ∧
      ∀ Amax : ℝ, 0 ≤ Amax →
        (∀ y z, ‖actual y z‖ ≤ Amax) →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
          (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (Amax + ε) * T + W) := by
  intro d J N m L R H bits b F Vars _ _ G X I
  intro p x τ g M V hVM n hm₁ hM hV hl hr hn hm hJ raw bad Ω η ε W f hjet hb hε hW
  intro perm A point v basis actual hpoint hgood
  obtain ⟨inv,err,B,Z,hinv,hbi,huniq,cut,hZ,diag,rank,small,bound,price⟩ :=
    Q484.Mixed.u10CutWitness (H := H) (bits := bits) (b := b) (m := m) (L := L) (R := R)
      Q484.Mixed.u10BoxZNorm p x τ g M V hVM hl hr hn hm hJ raw bad f
      hjet hb hε hW hpoint hgood
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm₁
  obtain ⟨hu,ht,χ,q,hq,_,_,samples⟩ :=
    Q484.Mixed.u10InverseSample (k := 1) J g (fun _ => M) (fun _ => V)
      ((m:ℝ)^n) (fun _ => hVM) (one_le_pow₀ hm') (fun _ => hM) (fun _ => hV)
  obtain ⟨_,_,_,hT,_,unique⟩ := samples (0 : Fin 1)
  have hU := (unique inv hinv).2
  refine ⟨inv,err,B,Z,hinv,hbi,huniq,cut,hZ,diag,rank,small,bound,?_⟩
  intro U T
  exact ⟨hU,hT,fun Amax ha hA => price U T Amax hu ht ha hU hT hA⟩
