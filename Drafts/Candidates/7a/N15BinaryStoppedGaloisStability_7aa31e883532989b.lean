import Q484.Quant.MixedFixedNode
import Q484.Mixed.ReduceOrdered
import Q484.Stopping.SamplingModulus
import N15BinaryGroupCount
import N15BinaryPointwiseWindowStable
import N15BinarySampledCountDensity
import N15BinaryStoppedSourceCount

namespace Q484.Quant
open Filter Q484.Mixed Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset Q484.QuantTheta
open scoped Classical Topology Matrix
set_option maxHeartbeats 9000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192

theorem n15BinaryStoppedGaloisStability :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.OnePlaceFull Q484.TraceNext Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real IsDedekindDomain Filter Q484.Scales Q484.Perimeter Asymptotics Q484.Corners Q484.Compression Q484.General Q484.MovingCompare NumberField Q484.Stopping Q484.Main in
open scoped CategoryTheory.MonObj Classical NumberField Matrix in
∀ {«ι» K : Type} [Fintype «ι»] [DecidableEq «ι»] [Nonempty «ι»]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : «ι» → K}
    {x : QuantitativeInput r u E z} (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : Fin d ≃ Letter «ι») {A C : ℝ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    {τ : ℂ} {U : Matrix «ι» «ι» ℂ} {v : «ι» → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u),
    let k := Fintype.card «ι» * r
    let a := exponent d k
    ∀ {β L : ℝ}, 0 < L →
    (∀ w : ℕ, w ≤ u-j → a*((1+x.θ)*(k:ℝ))*w < L) →
    let D₂ := fun n i => (x.powerStage A n i) ^ ((⌊Real.log 2 * (x.powerStage A n i) ^ β / Real.log (x.powerStage A n i)⌋₊ : ℝ) / L)
    PaperScale m (fun n => ⌈D₂ n (stage n)⌉₊) →
    Tendsto (fun n => D₂ n j) atTop atTop →
    Tendsto (fun n => Real.log (D₂ n j) / x.powerStage A n j) atTop (nhds 0) →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (D₂ n j)) atTop (nhds 0) →
    ∀ (hτ : τ ≠ 0) (hu : U.det ≠ 0) (hk : 2 ≤ k) (ht : 0 < x.θ) (ht1 : x.θ < 1)
    (e₁ : ℕ) (Z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (E₀ c K₀ C₀ : ℝ) (hz : 41 ≤ Z) (hE : 2*(2*(Z+1)+1) ≤ E₀)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ Z) (hC₀ : 0 ≤ C₀)
    (cost T C₂ : ℝ) (hT : 49 ≤ T) (hcost : 46 ≤ cost) (huz : cost+2 ≤ Z) (hb : 0 < β) (hb₁ : β < 1) (hg : L * β < a),

    ∀ {B Ω : Type} [Field B] [NumberField B] [Field Ω] [CharZero Ω]
      [Algebra B Ω] [IsAlgClosure B Ω] {AV : AbelianVariety B}
      [AlgebraicGeometry.IsIntegral AV.variety.left] {J : Type} [Fintype J]
      (extn : VectorExtension AV) (R : extn.points × Additive (J → Bˣ))
      (hdense : DenseRange (fun n : ℤ =>
        pointSupport AV.variety (n • extn.project (fieldSource B) R.1).toMul))
      (hind : ∀ z : J → ℤ, (∏ i, (R.2.toMul i : B)^z i) = 1 → z = 0)
      {c₁ : ℕ} (cd : SchemeRemond extn J R c₁ Ω) (hc₁ : 0 < c₁)
      (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Algebra B (F n)]
      [∀ n, Algebra (F n) Ω] [∀ n, IsScalarTower B (F n) Ω]
      [∀ n, Normal B (F n)] [∀ n, FiniteDimensional B (F n)]
      [∀ n, Fintype (F n ≃ₐ[B] F n)] (Q : ∀ n, vectorPoints extn J (F n)),
    let y := fun n => x.powerStage A n (stage n)
    let rows := fun n => powerForms k τ U v C (x.powerStage A n (u-1)) (x.powerStage A n) (stage n)
    let N := fun n => m n ^ k
    let P := fun n => primeWindowSet ⌊y n⌋₊
    let W := fun n (l : ↥(P n)) => reducedEquationLattice l.val (rows n)
    ∀ (label : ∀ n, («ι» → ZMod (N n)) →+ vectorPoints extn J (F n))
      (comp : ∀ n, ∀ l : ↥(P n), Submodule (ZMod l.val) (TensorWord «ι» k → ZMod l.val))
      [∀ n, ∀ l : ↥(P n), Fintype (comp n l →ₗ[ZMod l.val] W n l)]
      (hcomp : ∀ n, ∀ l : ↥(P n), IsCompl (W n l) (comp n l)),
      (∀ᶠ n in atTop, N n • Q n = vectorMarked extn J R ∧ Function.Injective (label n) ∧
        ∀ t : vectorPoints extn J (F n), N n • t = 0 → ∃ w, label n w = t) →
      ∀ᶠ n in atTop, stage n = j →
      letI := vectorAction extn J (F n)
      letI : NumberField (F n) := towerNumberField B (F n)
      ∀ [NeZero (N n)] (imag : B), imag ^ 2 = -1 →
      ∀ (hi : Function.Injective (label n))
        (ho : ∀ t : vectorPoints extn J (F n), N n • t = 0 → ∃ w, label n w = t)
        (hf : ∀ γ : F n ≃ₐ[B] F n, vectorAct extn J γ (N n • Q n) = N n • Q n)
        (g : (F n ≃ₐ[B] F n) → (Matrix (Fin d) (Fin d) (ZMod (N n)))ˣ),
        (∀ γ, g γ = reindexUnit e (globalLetter (label n) hi ho (Q n) hf γ)) →
        (Module.finrank ℚ (F n) : ℝ) + Q484.Division.rootDiscr (F n) ≤ (m n : ℝ)^e₁ →
        Q484.Local.complexBallApproximation (F n) →
        CommonSource (k:=k) (d:=d) (m:=m n) (F:=F n) B x.θ ⌈D₂ n j⌉₊ K₀ C₀ (cost-1) T C₂ g
          ((periodDiagonal τ U * jetMatrix v).submatrix e e)ᵀ →
        ∀ w : «ι» → ℂ, ∀ l ∈ equationSpace ℂ (rows n),
          tensorShear k w l ∈ equationSpace ℂ (rows n) := by
  classical
  intro «ι» K _ _ _ _ _ _ r u E z x hr d hd e A C hA hsize τ U v p stage q m stop j hj
  intro k a β L hL gap D₂ scale top sub row hτ hu hk ht ht1 e₁ Z targets data ext flux seed
  intro E₀ c K₀ C₀ hz hE hc hzc hC₀ cost T C₂ hT hcost huz hb hb₁ hg
  intro B Ω _ nf _ _ _ ac AV _ J _ extn R hdense hind c₁ cd hc₁ F _ _ _ _ _ _ _ Q
  intro y rows N P W label comp _ hcomp marks
  have count := n15BinaryStoppedSourceCount hr hd e hA hsize stop j hj
    (β:=β) (L:=L) hL gap scale top sub row hτ hu hk ht ht1 e₁ Z targets data ext flux seed
    E₀ c K₀ C₀ hz hE hc hzc hC₀ cost T C₂ hT hcost huz
  have hkpos : 0 < k := by omega
  have hjt : ∀ᶠ n in atTop, stage n < u := stop.range.mono fun _ h => h.1
  obtain ⟨hy,hbits⟩ := x.moving_stage (by exact_mod_cast hkpos) hA (show (0:ℝ) ≤ 4 by norm_num) stage hjt
  unfold Stopped at stop
  have hmod : ∀ᶠ n in atTop, (0 < N n ∧ ∀ l : ↥(P n), l.val ∣ N n) ∧ q n ∣ N n := by
    filter_upwards [stop] with n h
    obtain ⟨_,hm,_,_,_,hw,cond,_⟩ := h
    obtain ⟨hn,hqn,hdv,_⟩ := sampling_modulus (P n) (q n)
      (Module.finrank ℤ (integralSolutions (rows n))) k
      (fun _ hp => (primeWindow_mem hp).2.2) cond.1 hw hkpos
    unfold N
    rw [hm]
    exact ⟨⟨hn,hdv⟩,hqn⟩
  have hdiv := hmod.mono fun _ h => h.1
  obtain ⟨ρ,hreal,hρ⟩ := mixed_cd_eventual_window extn J R hdense hind cd hc₁ «ι» k N
    (fun n => ⌊y n⌋₊) (tendsto_nat_floor_atTop.comp hy) hdiv F Q label marks
  have stable := n15BinaryPointwiseWindowStable k rows y (fun n => x.rowBits A 4 n (stage n))
    hy hbits (stop.mono fun _ h => h.2.2.2.2.1) hb hb₁ hL hg
    (Module.finrank ℚ B) (G:=fun n => F n ≃ₐ[B] F n) comp hcomp ρ hρ
  filter_upwards [stop,hmod,count,stable,hreal,hy.eventually real_prime_window,
    hy.eventually (n15BinaryGroupCount hb).1] with n h hm hcount hs he hp hbin
  intro hjn action nf' nz imag himag hi ho hf g hgal field ball src
  letI : IsGalois B (F n) := towerGalois B (F n)
  let act := globalOrdered (label n) hi ho (Q n) hf k
  have heq : ρ n = fun l => reduceRepresentation (hm.1.2 l) act := by
    funext l
    exact (he l (hm.1.2 l) hi ho hf).trans
      (reduce_ordered_any (hm.1.2 l) (label n) hi ho (Q n) hf k _).symm
  apply hs
  rw [heq]
  obtain ⟨_,hindex,_,_,_,_,cond,_⟩ := h
  apply n15BinarySampledCountDensity (K:=B) (F:=F n) (β:=β) (lam:=L) (a:=a)
    cond hindex hm.2 hm.1.2 act (zero_lt_one.trans hbin.1) ((mul_pos hL hb).trans hg)
    (fun l hl => (hp.2.2 l hl).1.le) hbin.2.1
  have ready := hcount hjn (B:=B) (F:=F n) imag himag act g
    (globalLetter (label n) hi ho (Q n) hf) (fun _ => rfl) hgal field ball src
  simpa only [rows,y,hjn] using ready

end Q484.Quant
