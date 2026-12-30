import Q484.Quant.MixedFixedNode
import N15BinaryGroupCount
import N15BinaryOrbitDensity
import N15BinaryPointwiseWindowStable
namespace Q484.Quant
open CategoryTheory AlgebraicGeometry Filter Q484.Quant Q484.Mixed Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset
open scoped CategoryTheory.MonObj Classical Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem n15BinaryMixedFixedStability :
open CategoryTheory AlgebraicGeometry Filter Q484.Quant Q484.Mixed Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset in
open scoped CategoryTheory.MonObj Classical Topology in
∀ {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left] {T : Type} [Fintype T]
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R.1).toMul))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K)^z i) = 1 → z = 0)
    {c : ℕ} (cd : SchemeRemond E T R c Ω) (hc : 0 < c)
    (k : ℕ) (F : ℕ → Set (TensorWord Idx k → ℤ))
    (y : ℕ → ℝ) (bits N q : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hbits : Tendsto (fun i => (bits i : ℝ) * Real.log (y i) / y i) atTop (nhds 0))
    (hrows : ∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ bits i)
    {β lam a : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < lam) (hg : lam * β < a)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, vectorPoints E T (L r)),
    let P := fun r => primeWindowSet ⌊y r⌋₊
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ᶠ r in atTop, 0 < N r ∧ ∀ l : ↥(P r), l.val ∣ N r) →
    (∀ᶠ r in atTop, q r ∣ N r) →
    ∀ (label : ∀ r, (Idx → ZMod (N r)) →+ vectorPoints E T (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
      [∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l)]
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop,
        N r • Q r = vectorMarked E T R ∧
        Function.Injective (label r) ∧
        ∀ t : vectorPoints E T (L r), N r • t = 0 → ∃ u, label r u = t) →
      ∀ᶠ r in atTop, (∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ t : vectorPoints E T (L r), N r • t = 0 → ∃ u, label r u = t)
        (hf : ∀ g : L r ≃ₐ[K] L r, vectorAct E T g (N r • Q r) = N r • Q r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        letI := vectorAction E T (L r)
        letI : NumberField (L r) := towerNumberField K (L r)
        letI : IsGalois K (L r) := towerGalois K (L r)
        Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
          (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
          (⌊Real.log 2 * y r ^ β / Real.log (y r)⌋₊) ⌈y r⌉₊ z ((⌈(y r ^ ((⌊Real.log 2 * y r ^ β / Real.log (y r)⌋₊ : ℝ) / lam))⌉₊ : ℝ) ^ (-a)))) →
      ∀ x : Idx → ℂ, ∀ v ∈ equationSpace ℂ (F r),
        tensorShear k x v ∈ equationSpace ℂ (F r) := by
  intro K Ω _ nf _ _ _ ac A _ T _ Idx _ _ E R hdense hind c cd hc k F y bits N q hy hbits hrows β lam a hb hb' hl hg L _ _ _ _ _ _ _ Q
  intro P W hdiv hq label B _ hB data
  have hyt : Tendsto (fun i => ⌊y i⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hy
  obtain ⟨ρ, hreal, hρ⟩ := mixed_cd_eventual_window E T R hdense hind cd hc Idx k N
    (fun i => ⌊y i⌋₊) hyt hdiv L Q label data
  have hst := n15BinaryPointwiseWindowStable k F y bits hy hbits hrows hb hb' hl hg
    (Module.finrank ℚ K) (G := fun r => L r ≃ₐ[K] L r) B hB ρ hρ
  have hpos := (n15BinaryGroupCount hb).1
  filter_upwards [hdiv, hq, data, hst, hreal, hy.eventually real_prime_window,
    hy.eventually hpos] with r hr hqr hh hs he hp hbin
  intro models
  apply hs
  let _ : NeZero (N r) := ⟨hr.1.ne'⟩
  let _ : NumberField (L r) := towerNumberField K (L r)
  let _ : IsGalois K (L r) := towerGalois K (L r)
  letI := vectorAction E T (L r)
  have hf : ∀ g : L r ≃ₐ[K] L r, vectorAct E T g (N r • Q r) = N r • Q r := by
    intro g
    rw [hh.1]
    exact vectorAct_marked E T g R
  have heq : ρ r = fun l => galOrdered (hr.2 l) (label r) hh.2.1 hh.2.2 (Q r) hf k :=
    funext fun l => he l (hr.2 l) hh.2.1 hh.2.2 hf
  rw [heq]
  exact n15BinaryOrbitDensity (F := K) (K := L r) (β := β) (L := lam) (a := a)
    k (P r) hqr hr.2 (F r) (B r) (hB r) (label r) hh.2.1 hh.2.2 (Q r) hf
    (zero_lt_one.trans hbin.1) hl ((mul_pos hl hb).trans hg)
    (fun p h => (hp.2.2 p h).1.le) hbin.2.1
    (fun z => Or.inr (models hqr hr.2 hh.2.1 hh.2.2 hf z))

end Q484.Quant
