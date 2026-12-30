import N4PhysicalPullTaylor

open Q484.Mixed Q484.Smooth Q484.Arch Q484.MovingCompare
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Mixed.n4PhysicalSingleMask :
open scoped Classical in
∀ {A G F Vars : Type} [DecidableEq A] [Fintype A] [Fintype G] [Field F] {d J : ℕ}
  (hJ : 0 < J) (e : G ≃ A) (s center : Equiv.Perm A) (x : Vars → F)
  (raw : Matrix (Q484.Smooth.JetIndex d J × A) (Q484.Smooth.JetIndex d J × A) (MvPolynomial Vars F))
  (a : Multiplicative A → (Fin d → ℕ) → F) (τ : F →+* ℂ)
  (ξ : A → Fin d → ℝ) (point : G → Fin d → ℝ)
  (bad : Finset A) (region : Set (Fin d → ℝ)) (η : ℝ)
  (M : Matrix (Fin d) (Fin d) ℂ) (f : (Fin d → ℂ) → ℂ)
  (R ℓ H bits m a₀ : ℕ) (ε W : ℝ),
  0 < R → 2*d+1 ≤ a₀ → bad.card * R^40 ≤ Fintype.card A →
  Q484.FourierCut.retainedJets region η ℓ H bits J (Q484.FourierCut.symbolDirections M) f →
  (Fintype.card (Q484.Smooth.JetIndex d J × Multiplicative A) : ℝ)*(1/2:ℝ)^bits ≤ ε →
  (2*(m:ℝ)^2+1)^d * 2^H ≤ W →
  raw.map (MvPolynomial.eval x) = Q484.Mixed.physicalRegister J a →
  (∀ z, ξ (center (s (e z))) = point z) →
  (∀ y ∉ bad, 3 * η ≤ Metric.infDist (ξ y) regionᶜ) →
  (∀ y : Multiplicative A, center y.toAdd ∉ bad → ∀ j : Fin d → ℕ, (∑ t, j t) ≤ J →
    τ (a y j) = Q484.FourierCut.holoMultiDeriv (Q484.FourierCut.symbolDirections M) j f
      (fun t => (ξ (center y.toAdd) t : ℂ)) / ∏ t, ((j t).factorial : ℂ)) →
  let pulled := bad.map ((e.trans s).trans center).symm.toEmbedding
  pulled.card = bad.card ∧
  2*d+1 ≤ a₀ ∧
  Q484.FourierCut.retainedJets region η ℓ H bits J (Q484.FourierCut.symbolDirections M) f ∧
  pulled.card * R^31 ≤ 1 * Fintype.card G ∧
  (Fintype.card (Q484.Smooth.JetIndex d J × G) : ℝ)*(1/2:ℝ)^bits ≤ ε ∧
  (2*(m:ℝ)^2+1)^d * 2^H ≤ W ∧
  (∀ z ∉ pulled, 3 * η ≤ Metric.infDist (point z) regionᶜ) ∧
  ∀ z ∉ pulled, ∀ j : Fin d → ℕ, Q484.Smooth.jetDegree j < J →
    τ (Q484.Mixed.physicalColumn hJ
      ((Q484.Local.waveShear (Q484.Mixed.nodePerm d J e s) (Q484.Mixed.pullNode e raw)).map
        (MvPolynomial.eval x)) z j) =
      Q484.FourierCut.holoMultiDeriv (Q484.FourierCut.symbolDirections M) j f
        (fun t => (point z t : ℂ)) / ∏ t, ((j t).factorial : ℂ) := by
  intro A G F Vars _ _ _ _ d J hJ e s center x raw a τ ξ point bad region η M f R ℓ H bits m a₀ ε W
    hr hcap hb hjet hε hW he hp ht ha pulled
  have he' : raw.map (MvPolynomial.eval x) =
      physicalRegister J (fun y : A => a (Multiplicative.ofAdd y)) := by
    rw [he]
    apply Matrix.ext
    intro i j
    simp only [physicalRegister, shiftedJet, Matrix.of_apply, globalJetOrder,
      Equiv.coe_fn_mk, Equiv.refl_apply]
    split_ifs <;> first | rfl | contradiction
  obtain ⟨hc, tube, coeff⟩ := Q484.Mixed.n4PhysicalPullTaylor hJ e s center x raw
    (fun y => a (Multiplicative.ofAdd y)) τ ξ point bad region η M f he' hp ht
    (fun y hy => ha (Multiplicative.ofAdd y) hy)
  refine ⟨hc, hcap, hjet, ?_, ?_, hW, tube, coeff⟩
  · rw [hc, one_mul, Fintype.card_congr e]
    exact (Nat.mul_le_mul_left bad.card (Nat.pow_le_pow_right hr (show 31 ≤ 40 by decide))).trans hb
  · rw [Fintype.card_congr (Equiv.prodCongr (Equiv.refl (JetIndex d J)) (e.trans Multiplicative.ofAdd))]
    exact hε
