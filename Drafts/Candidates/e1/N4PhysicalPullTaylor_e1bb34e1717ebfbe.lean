import N4PhysicalPullColumn
import N4PhysicalSampleReceive

theorem Q484.Mixed.n4PhysicalPullTaylor :
open scoped Classical in
∀ {A G F Vars : Type} [DecidableEq A] [Field F] {d J : ℕ}
  (hJ : 0 < J) (e : G ≃ A) (s center : Equiv.Perm A) (x : Vars → F)
  (raw : Matrix (Q484.Smooth.JetIndex d J × A) (Q484.Smooth.JetIndex d J × A) (MvPolynomial Vars F))
  (a : A → (Fin d → ℕ) → F) (τ : F →+* ℂ)
  (ξ : A → Fin d → ℝ) (point : G → Fin d → ℝ)
  (bad : Finset A) (region : Set (Fin d → ℝ)) (η : ℝ)
  (M : Matrix (Fin d) (Fin d) ℂ) (f : (Fin d → ℂ) → ℂ),
  raw.map (MvPolynomial.eval x) = Q484.Mixed.physicalRegister J a →
  (∀ z, ξ (center (s (e z))) = point z) →
  (∀ y ∉ bad, 3 * η ≤ Metric.infDist (ξ y) regionᶜ) →
  (∀ y, center y ∉ bad → ∀ j : Fin d → ℕ, (∑ t, j t) ≤ J →
    τ (a y j) = Q484.FourierCut.holoMultiDeriv (Q484.FourierCut.symbolDirections M) j f
      (fun t => (ξ (center y) t : ℂ)) / ∏ t, ((j t).factorial : ℂ)) →
  let pulled := bad.map ((e.trans s).trans center).symm.toEmbedding
  pulled.card = bad.card ∧
  (∀ z ∉ pulled, 3 * η ≤ Metric.infDist (point z) regionᶜ) ∧
  ∀ z ∉ pulled, ∀ j : Fin d → ℕ, Q484.Smooth.jetDegree j < J →
    τ (Q484.Mixed.physicalColumn hJ
      ((Q484.Local.waveShear (Q484.Mixed.nodePerm d J e s) (Q484.Mixed.pullNode e raw)).map
        (MvPolynomial.eval x)) z j) =
      Q484.FourierCut.holoMultiDeriv (Q484.FourierCut.symbolDirections M) j f
        (fun t => (point z t : ℂ)) / ∏ t, ((j t).factorial : ℂ) := by
  intro A G F Vars _ _ d J hJ e s center x raw a τ ξ point bad region η M f he hp ht ha pulled
  have good (z : G) (hz : z ∉ pulled) : center (s (e z)) ∉ bad := by
    intro hm
    exact hz (Finset.mem_map.mpr ⟨_, hm, ((e.trans s).trans center).symm_apply_apply z⟩)
  refine ⟨Finset.card_map (s := bad) ((e.trans s).trans center).symm.toEmbedding, ?_, ?_⟩
  · intro z hz
    rw [← hp z]
    exact ht _ (good z hz)
  · intro z hz j hj
    rw [Q484.Mixed.n4PhysicalPullColumn hJ e s x raw a he z j hj, ← hp z]
    exact ha _ (good z hz) j hj.le
