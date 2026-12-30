import Q484.Quant.PrimeInvariance
import N15BinaryGroupCount
import N15BinaryStageBudget
namespace Q484.Quant
open Q484.Stopping Filter Finset
open scoped Classical
set_option maxHeartbeats 2500000
theorem n15BinaryPrimeInvariance :
∀ {β L a c : ℝ}, 0 < β → β < 1 → 0 < L → 0 < c → L * β < a → ∀ V : ℝ,
    ∀ᶠ y : ℝ in atTop, ∀ {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))

    (R M d : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ d)
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hc : 2 * d ≤ pool.card) (hne : pool.Nonempty)
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    [∀ p : ↥pool, Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (hρ : ∀ p : ↥pool, ∃ (g : G) (c : ZMod p.val), ∀ v : κ → ZMod p.val,
      (A.map (Int.castRingHom (ZMod p.val))).mulVec v = c • ρ p g v)
    (hcount : c * y / Real.log y ≤ pool.card)
    (hbound : ∀ p ∈ pool, (p : ℝ) ≤ 2 * y)
    (upper : ∀ z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F,
      ((univ.filter (fun g => complementEvent
        (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ (⌊Real.log 2 * y ^ β / Real.log y⌋₊) g z)).card : ℝ)
        / (univ : Finset G).card ≤ V * (y ^ ((⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) / L)) ^ (-a)),
    ∀ v ∈ equationSpace ℂ F, T v ∈ equationSpace ℂ F := by
  intro β L a c hb hb' hl hc hg V
  have bounds : ∀ᶠ y : ℝ in atTop, 0 < ⌊Real.log 2 * y ^ β / Real.log y⌋₊ ∧
      (⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) * Real.log y ≤ y ^ β := by
    filter_upwards [(n15BinaryGroupCount hb).1] with y h
    exact ⟨h.2.1, h.2.2.2.2⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    n15BinaryStageBudget hb hb' hl hc hg (3 * V + 1) bounds] with y hy hbudget
  intro κ G _ _ _ F A T hT R M d hR hA hsize pool hp hcard hne B _ h ρ hρ hcount hbound upper v hv
  by_contra hm
  obtain ⟨k,x,hk,_,h0,h1,hx,hbgt⟩ := hbudget.2.2 pool.card hcount
  have low : ∀ p ∈ pool, 1 / (2 * y) ≤ 1 / (p : ℝ) := by
    intro p hp'
    have hprime : p.Prime := (hp ⟨p,hp'⟩).out
    exact one_div_le_one_div_of_le (by exact_mod_cast hprime.pos) (hbound p hp')
  obtain ⟨t,ht,hmov,he⟩ := prime_tests_scaled F A T hT ⟨v,hv,hm⟩ R M d hR hA hsize
    pool hcard hne B h ρ hρ hk low h0 h1 hx hbgt.le
  let E := complementEvent (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ (⌊Real.log 2 * y ^ β / Real.log y⌋₊)
  have hD : 0 < (y ^ ((⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) / L)) := Real.rpow_pos_of_pos hy _
  have hu := matching_upper (A := V) (a := a) univ univ E hD univ_nonempty univ_nonempty
    (fun z _ => upper z)
  obtain ⟨z,hz,hle⟩ := common_complement_count univ t univ
    (successThreshold (3 * V + 1) (2 * a) ((y ^ ((⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) / L))) _)
    (movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ) E ht univ_nonempty hmov he
  exact (hu z hz).not_ge hle

end Q484.Quant
