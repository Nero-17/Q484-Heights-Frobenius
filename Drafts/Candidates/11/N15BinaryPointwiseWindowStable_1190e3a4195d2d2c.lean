import Q484.Quant.FixedNode
import N15BinaryWindowInvariance

namespace Q484.Quant
open Filter Topology Q484.Main Q484.Stopping Q484.Readout Finset
open scoped Classical
set_option maxHeartbeats 2500000

theorem n15BinaryPointwiseWindowStable :
open Q484.Quant Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset Filter in
open scoped Classical Topology in
∀ {Idx₀ : Type} [Fintype Idx₀] [DecidableEq Idx₀] (k : ℕ) (F : ℕ → Set (TensorWord Idx₀ k → ℤ))
    (y : ℕ → ℝ) (bits : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hbits : Tendsto (fun i => (bits i : ℝ) * Real.log (y i) / y i) atTop (𝓝 0))
    (hrows : ∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ bits i)
    {β L a : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < L) (hg : L * β < a) (V : ℝ)
    {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)],
    let P := fun i => primeWindowSet ⌊y i⌋₊
    let W := fun i (l : ↥(P i)) => reducedEquationLattice l.val (F i)
    ∀ (B : ∀ i, ∀ l : ↥(P i), Submodule (ZMod l.val) (TensorWord Idx₀ k → ZMod l.val))
      [∀ i, ∀ l : ↥(P i), Fintype (B i l →ₗ[ZMod l.val] W i l)]
      (h : ∀ i, ∀ l : ↥(P i), IsCompl (W i l) (B i l))
      (ρ : ∀ i, ∀ l : ↥(P i), G i →* ((TensorWord Idx₀ k → ZMod l.val) ≃ₗ[ZMod l.val]
        (TensorWord Idx₀ k → ZMod l.val))),
      (∀ w : Idx₀ → ℤ, ∀ᶠ i in atTop, ∀ l : ↥(P i), ∃ g : G i,
        ∀ z : TensorWord Idx₀ k → ZMod l.val,
          ρ i l g z = ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z) →
      ∀ᶠ i in atTop, (∀ z : ∀ l : ↥(P i), B i l →ₗ[ZMod l.val] W i l,
        ((univ.filter (fun g : G i => complementEvent (W i) (B i) (h i) (ρ i)
          (⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊) g z)).card : ℝ) / (univ : Finset (G i)).card ≤
          V * (y i ^ ((⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊ : ℝ) / L)) ^ (-a)) →
      ∀ x : Idx₀ → ℂ, ∀ v ∈ equationSpace ℂ (F i),
        tensorShear k x v ∈ equationSpace ℂ (F i) := by
  intro Idx₀ _ _ k F y bits hy hbits hrows β L a hb hb' hl hg V G _ _
  intro P W B _ h ρ hρ
  obtain ⟨tests, htst⟩ := shear_tests Idx₀ k
  have he : ∀ᶠ i in atTop, ∀ w ∈ tests,
      (∀ z : ∀ l : ↥(P i), B i l →ₗ[ZMod l.val] W i l,
        ((univ.filter (fun g : G i => complementEvent (W i) (B i) (h i) (ρ i)
          (⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊) g z)).card : ℝ) / (univ : Finset (G i)).card ≤
          V * (y i ^ ((⌊Real.log 2 * y i ^ β / Real.log (y i)⌋₊ : ℝ) / L)) ^ (-a)) →
      ∀ v ∈ equationSpace ℂ (F i),
        tensorShear k (fun j => (w j : ℂ)) v ∈ equationSpace ℂ (F i) := by
    apply (eventually_all_finset tests).mpr
    intro w _
    obtain ⟨M,hM⟩ := intTensorShear_bound k w
    filter_upwards [hy.eventually (n15BinaryWindowInvariance hb hb' hl hg V),
      minor_size (Fintype.card (TensorWord Idx₀ k)) M y bits hy hbits,
      hrows, hρ w] with i ht hd hr hact
    intro hu
    obtain ⟨d,hsize,hminor⟩ := hd
    refine ht (F i) (intTensorShear k w)
      (tensorShear k (fun j => (w j : ℂ))).toLinearMap (intTensorShear_action k w)
      (2 ^ bits i) M d hr hM hminor hsize (B i) (h i) (ρ i) ?_ hu
    intro l
    obtain ⟨g,hg⟩ := hact l
    exact ⟨g,1,fun v => by rw [one_smul, hg]⟩
  exact he.mono fun i hi hu => htst _ (fun w hw => hi w hw hu)

end Q484.Quant
