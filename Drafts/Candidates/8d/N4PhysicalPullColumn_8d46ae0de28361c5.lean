import Q484.MixedFull.NodeRaw

theorem Q484.Mixed.n4PhysicalPullColumn :
∀ {A G F Vars : Type} [DecidableEq A] [Field F] {d J : ℕ}
    (hJ : 0 < J) (e : G ≃ A) (s : Equiv.Perm A) (x : Vars → F)
    (raw : Matrix (Q484.Smooth.JetIndex d J × A) (Q484.Smooth.JetIndex d J × A) (MvPolynomial Vars F))
    (a : A → (Fin d → ℕ) → F),
    raw.map (MvPolynomial.eval x) = Q484.Mixed.physicalRegister J a →
    ∀ (z : G) (j : Fin d → ℕ), Q484.Smooth.jetDegree j < J →
      Q484.Mixed.physicalColumn hJ
        ((Q484.Local.waveShear (Q484.Mixed.nodePerm d J e s) (Q484.Mixed.pullNode e raw)).map
          (MvPolynomial.eval x)) z j = a (s (e z)) j := by
  intro A G F Vars _ _ d J hJ e s x raw a he z j hj
  rw [Q484.Mixed.pullNode_eval, he, Q484.Mixed.physicalColumn, dite_eq_left hj]
  simp [Q484.Mixed.physicalRegister, Q484.Arch.shiftedJet, Q484.Smooth.globalJetOrder]
