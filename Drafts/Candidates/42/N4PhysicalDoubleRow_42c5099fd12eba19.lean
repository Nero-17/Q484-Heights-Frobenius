import Q484.QuantFull.AnalyticRow
import N4PhysicalBadPull
import N4PhysicalPullColumn

open Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Mixed.n4PhysicalDoubleRow :
open Q484.Mixed Q484.Smooth Q484.FourierCut Q484.Arch Q484.Local Q484.ChartPhysical in
open scoped Classical in
∀ {F A U T : Type} [Field F] [Fintype A] [DecidableEq A] [Fintype U] [Fintype T]
    {d N J m ℓ R a₀ : ℕ} [NeZero N] (hJ : 0 < J)
    (τ : F →+* ℂ) (x : (U ⊕ T) → F)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (M : Matrix (Fin d) (Fin d) ℂ)
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s : Equiv.Perm A)
    (P : A → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    (row : A → ℕ) (ζ : A → T → Fˣ) (a : T → ℤ) (t : Fin d)
    (w : Fin d → F) (order : ℕ) (ε W : ℝ),
    0 < R → 2*d+2 ≤ a₀ →
    Q484.QuantTheta.AnalyticRow J m ℓ R τ x g M e s P row ζ a t w order ε W →
    let Q := fun y => correctedTorusJet U (row y) N (ζ y) a t (markedWeight U a t w) order
    let raw := productJet J (fun y => Q484.Mixed.jetConvolution (P y) (Q y))
    let sample := (waveShear (nodePerm d J e s) (pullNode e raw)).map (MvPolynomial.eval x)
    let point := fun z : Multiplicative (Fin d → ZMod N) =>
      gridPoint (residuePoint (g.val.mulVec z.toAdd))
    ∃ (b H bits : ℕ) (bad : Finset (Multiplicative (Fin d → ZMod N)))
      (region : Set (Fin d → ℝ)) (η : ℝ) (f : (Fin d → ℂ) → ℂ),
      2*d+b ≤ a₀ ∧
      retainedJets region η ℓ H bits J (symbolDirections M) f ∧
      bad.card * R^31 ≤ b * Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      (Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod N)):ℝ)*(1/2:ℝ)^bits ≤ ε ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ W ∧
      (∀ z ∉ bad, 3 * η ≤ Metric.infDist (point z) regionᶜ) ∧
      (∀ z ∉ bad, ∀ j : Fin d → ℕ, jetDegree j < J →
        τ (physicalColumn hJ sample z j) =
          holoMultiDeriv (symbolDirections M) j f (fun i => (point z i : ℂ)) /
            ∏ i, ((j i).factorial : ℂ)) := by
  intro F A U T _ _ _ _ _ d N J m ℓ R a₀ _ hJ τ x g M e s P row ζ a t w order ε W hr hcount hrow
  intro Q raw sample point
  obtain ⟨V, perm, flat, s₀, L₀, chart, cut, region, η, H, bits, f,
    _, hp, hc, ht, hjet, ht₀, hw, hε, hW, htube, hg⟩ := hrow
  obtain ⟨hbad, good⟩ := n4PhysicalBadPull g e s perm flat chart cut region η hr hp hc ht htube
  refine ⟨2, H, bits, _, region, η, _, hcount, hjet, hbad, hε, hW,
    fun z hz => (good z hz).2.2.2, ?_⟩
  intro z hz j hj
  obtain ⟨hy, hcut, heq, _⟩ := good z hz
  obtain ⟨hs, hL, hf, hP⟩ := hg (s (e z)) hy (htube _ hcut)
  have hcol := n4PhysicalPullColumn hJ e s x raw
    (fun y k => MvPolynomial.eval x (Q484.Mixed.jetConvolution (P y) (Q y) k))
    (evalProductJet x (fun y => Q484.Mixed.jetConvolution (P y) (Q y))) z j hj
  unfold sample point
  rw [hcol, ← heq]
  exact productAnalytic τ x (P (s (e z))) (Q (s (e z))) (symbolDirections M) _ f _
    hf (markedTorusSymbol_analytic _ _ _ _ _) hP
    (Filter.Eventually.of_forall (markedTorusSymbol_series τ x (row (s (e z))) N
      (ζ (s (e z))) a t w order (symbolDirections M) _ s₀ L₀ hs hL ht₀ hw)) j
