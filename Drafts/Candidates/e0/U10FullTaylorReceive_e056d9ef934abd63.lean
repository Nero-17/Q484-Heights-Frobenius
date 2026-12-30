import Q484.MixedSlots.ThreeGridExpansion
import Q484.MixedSlots.ThreeGridPlaceErrorN6
import Q484.Local.ReceivingTail

open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Mixed Q484.Arch MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
theorem Q484.ChartPhysical.u10FullTaylorReceive :
open Q484.ChartPhysical Q484.Local Q484.Smooth Q484.Mixed Q484.Arch MvPolynomial in
open scoped Classical in
∀ {K F E Vars ι G L : Type} [Field K] [Field F] [Algebra K F] [Field E]
  [Fintype Vars] [Fintype ι] [Fintype G] [DecidableEq G]
  [NontriviallyNormedField L] [CompleteSpace L] {d : ℕ} (J : ℕ)
  (x : Vars → F) (b : G → ι → F)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K) (q : MvPolynomial (Vars ⊕ ι) K)
  (values : G → ι → F) (π : Equiv.Perm G) (σ : F →+* L)
  (u : K →+* E) (ρ : E →+* L) (Γ : Vars → E)
  (bad : Finset G) (scale δ c C : ℝ) (z : L)
  (coord : G → L → ι → L) (mark : G → L → Vars → L)
  (A : G → (Fin d → ℕ) → ℕ → L)
  (P : ℕ → (Fin d → ℕ) → MvPolynomial Vars (MvPolynomial ι K)),
  (∀ a, ρ (u a) = σ (algebraMap K F a)) →
  (∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
  ‖z‖ < δ → ‖z‖ / δ ≤ (2 : ℝ)^(-c) → 0 ≤ scale → 0 < c → 41 ≤ c*C →
  (∀ y ∉ bad, ∀ i, coord y z i = σ (b y i)) →
  (∀ y ∉ bad, ∀ i, mark y z i = σ (x i)) →
  (∀ y ∉ bad, ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J →
    HasFPowerSeriesOnBall (fun t => eval₂Hom (eval₂Hom (ρ.comp u) (coord y t))
      (mark y t) (threeGridTaylor W q j))
      (FormalMultilinearSeries.ofScalars L (A y j)) 0 (ENNReal.ofReal δ)) →
  (∀ y ∉ bad, ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J →
    ∀ n, ‖A y j n‖ * δ ^ n ≤ (2 : ℝ)^scale) →
  (∀ y ∉ bad, ∀ j : Fin d → ℕ, (∑ i, j i) ≤ J → ∀ n ≤ ⌈C * scale⌉₊,
    eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (values (π y) i)))
      (fun i => ρ (Γ i)) (P n j) = A y j n * z ^ n) →
  let a := fun (y : G) (j : Fin d → ℕ) =>
    eval x (MvPolynomial.map (eval₂Hom (algebraMap K F) (b y)) (threeGridTaylor W q j))
  let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y))
    (∑ n ∈ Finset.range (⌈C * scale⌉₊ + 1), P n j))
  let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
    (eval (fun i => ρ (Γ i)))
  ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
    ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
    ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by
  intro K F E Vars ι G L _ _ _ _ _ _ _ _ _ _ d J x b W q values π σ u ρ Γ bad scale δ c C z coord mark A P
    compat ultra hz ratio hp hc budget hcoord hmark flow gauss layer a raw sample
  apply threeGridPlaceErrorN6 J values
    (fun j => ∑ n ∈ Finset.range (⌈C * scale⌉₊ + 1), P n j)
    π σ u ρ Γ compat a bad scale
  intro y hy j hj
  have inside : z ∈ Metric.eball (0 : L) (ENNReal.ofReal δ) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg _).trans_lt hz)).mpr hz
  have he : ρ.comp u = σ.comp (algebraMap K F) := RingHom.ext compat
  have hb : σ.comp (eval₂Hom (algebraMap K F) (b y)) =
      eval₂Hom (ρ.comp u) (coord y z) := by
    rw [he, show coord y z = fun i => σ (b y i) from funext (hcoord y hy)]
    ext <;> simp
  have hx : σ.comp ((eval x).comp (MvPolynomial.map (eval₂Hom (algebraMap K F) (b y)))) =
      eval₂Hom (eval₂Hom (ρ.comp u) (coord y z)) (mark y z) := by
    rw [← hb, show mark y z = fun i => σ (x i) from funext (hmark y hy)]
    ext <;> simp
  have hs : σ (a y j) = ∑' n : ℕ, A y j n * z ^ n := by
    change (σ.comp ((eval x).comp (MvPolynomial.map (eval₂Hom (algebraMap K F) (b y)))))
      (threeGridTaylor W q j) = _
    rw [hx]
    simpa [FormalMultilinearSeries.ofScalars] using
      ((flow y hy j hj).hasSum inside).tsum_eq.symm
  have hsum : eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (values (π y) i)))
      (fun i => ρ (Γ i)) (∑ n ∈ Finset.range (⌈C * scale⌉₊ + 1), P n j) =
      ∑ n ∈ Finset.range (⌈C * scale⌉₊ + 1), A y j n * z ^ n := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun n hn =>
      layer y hy j hj n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  rw [hsum]
  exact receivingSeriesTail ultra (A y j) z _ hz hs (gauss y hy j hj) le_rfl ratio hp hc budget
