import Q484.MixedFull.PhysicalWave

theorem Q484.Mixed.n12PhysicalColumnActualBound :
∀ {d J N : ℕ} {F Vars : Type} [Field F] [NeZero N],
    let G := Multiplicative (Fin d → ZMod N)
    let X := Q484.Smooth.JetIndex d J × G
    ∀ (p : Equiv.Perm G) (x : Vars → F) (τ : F →+* ℂ)
      (hJ : 0 < J) (raw : Matrix X X (MvPolynomial Vars F)) (Amax : ℝ),
    let perm := Equiv.prodCongr (Equiv.refl (Q484.Smooth.JetIndex d J)) p
    let A := (Q484.Local.waveShear perm raw).map (MvPolynomial.eval x)
    let actual := ((Q484.Local.waveShear perm (Q484.Mixed.physicalize hJ raw)).map (MvPolynomial.eval x)).map τ
    0 ≤ Amax →
    (∀ z : G, ∀ j : Fin d → ℕ, Q484.Smooth.jetDegree j < J →
      ‖τ (Q484.Mixed.physicalColumn hJ A z j)‖ ≤ Amax) →
    ∀ y z, ‖actual y z‖ ≤ Amax := by
  intro d J N F Vars _ _ G X p x τ hJ raw Amax perm A actual hmax hcol y z
  unfold actual perm
  rw [Q484.Mixed.physical_wave hJ raw p (MvPolynomial.eval x)]
  exact Q484.Mixed.physicalRegister_bound J (Q484.Mixed.physicalColumn hJ A)
    (fun a => ‖τ a‖ ≤ Amax) (by simpa using hmax) hcol y z
