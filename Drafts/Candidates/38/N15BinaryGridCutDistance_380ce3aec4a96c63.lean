import Q484.QuantFull.GridCorrected
import Q484.QuantFull.Corrected
import Q484.QuantFull.PermuteDist
import Q484.QuantFull.Stopped
import Q484.QuantFull.DistanceBoth
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter Q484.CompareFull Q484.OneEquation
open scoped Classical Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem n15BinaryGridCutDistance :
open Q484.Quant Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter Q484.CompareFull Q484.OneEquation in
open scoped Classical Matrix in
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}
  (x : QuantitativeInput r u E z) {d : ℕ} (e : Fin d ≃ Letter ι)
  (R : Type) [Field R] [CharZero R] [Algebra R ℂ]
  {A C : ℝ} {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
  {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
  (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (β L : ℝ),
  let k := Fintype.card ι * r
  let y := fun n => x.powerStage A n (stage n)
  let D := fun n => ⌈y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / L)⌉₊
  PaperScale m D →
  (∀ᶠ n in atTop, coeffHeight (x.f n) ≤ (m n : ℝ)) →
  ∀ (B : ℕ) (t : ℝ), ∀ᶠ n in atTop, stage n = j →
    let F := powerForms k τ U v C (x.powerStage A n (u-1)) (x.powerStage A n) j
    let V := equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (x.c n))
    let P := (m n:ℝ)*(D n:ℝ)^((1+x.θ)*exponent d k)
    (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
    ∀ w : ι → ℤ, (∀ i, (w i).natAbs ≤ (m n)^B) →
      let M := periodDiagonal τ U * jetMatrix (fun i => (w i : ℂ))
      Metric.infDist (WithLp.toLp 2 (sampleDirection (gridJets R x n e) w
        (fun _ => (M.submatrix e e)ᵀ)) : EuclideanSpace ℂ (Fin k → Fin d))
        (complexSpace (pull (wordEquiv k e) V) : Set _) ≤ (2:ℝ)^(-(P*smoothR (m n)^t)) := by
  intro ι K _ _ _ _ _ _ r u E z x d e R _ _ _ A C τ hτ U hu v p stage q m stop j β L k y D hp height B t
  let lev := fun n => naturalLevel C (x.powerStage A n (u-1)) (stage n)
  have ht : Tendsto lev atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [stop,hp.m_top.eventually (eventually_ge_atTop (2*l))] with n h hm
    have hhi : m n ≤ 2 * lev n := h.2.1.le.trans h.2.2.2.2.2.2.1.2.2.2.2.1
    omega
  filter_upwards [stop,height,ht.eventually (x.corrected_near hτ U hu v B),
    distanceBoth hp d k x.ht' (Real.sqrt (Fintype.card (Fin k → Fin d):ℝ)) t]
    with n h hheight corr dist
  intro hjn F V P stable w hw M
  unfold lev at corr
  rw [hjn] at h corr
  obtain ⟨_,hme,_,hclose,_,_,hcond,_⟩ := h
  have hl := hcond.2.2.2.1.trans hme.ge
  have hm := hme.le.trans hcond.2.2.2.2.1
  have hnorm : ‖fun i => (w i : ℂ)‖ ≤ (m n:ℝ)^B := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hw i
  have hc := corr (m n) hl hm n hheight _ stable hclose _ hnorm
  unfold M
  rw [gridCorrected]
  exact (permuteCutDist (wordEquiv k e) F (x.c n) hc).trans dist.2

end Q484.Quant
