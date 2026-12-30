import Q484.Quant.Pool
import N15BinaryPrimeInvariance

namespace Q484.Quant
open Q484.Stopping Q484.Main Filter Finset
open scoped Classical
set_option maxHeartbeats 2500000

theorem n15BinaryWindowInvariance :
open Q484.Quant Q484.Stopping Q484.Main Filter Finset in
open scoped Classical in
∀ {β L a : ℝ}, 0 < β → β < 1 → 0 < L → L * β < a → ∀ V : ℝ,
    ∀ᶠ y : ℝ in atTop, ∀ {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (R M d : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ d)
    (hd : 2 * (d : ℝ) ≤ Real.log 2 / 40 * y / Real.log y)
    (B : ∀ p : ↥(primeWindowSet ⌊y⌋₊), Submodule (ZMod p.val) (κ → ZMod p.val))
    [∀ p : ↥(primeWindowSet ⌊y⌋₊), Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (h : ∀ p : ↥(primeWindowSet ⌊y⌋₊), IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥(primeWindowSet ⌊y⌋₊), G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (hρ : ∀ p : ↥(primeWindowSet ⌊y⌋₊), ∃ (g : G) (c : ZMod p.val), ∀ v : κ → ZMod p.val,
      (A.map (Int.castRingHom (ZMod p.val))).mulVec v = c • ρ p g v)
    (upper : ∀ z : ∀ p : ↥(primeWindowSet ⌊y⌋₊), B p →ₗ[ZMod p.val] reducedEquationLattice p.val F,
      ((univ.filter (fun g => complementEvent
        (fun p : ↥(primeWindowSet ⌊y⌋₊) => reducedEquationLattice p.val F) B h ρ
          (⌊Real.log 2 * y ^ β / Real.log y⌋₊) g z)).card : ℝ) / (univ : Finset G).card ≤ V * (y ^ ((⌊Real.log 2 * y ^ β / Real.log y⌋₊ : ℝ) / L)) ^ (-a)),
    ∀ v ∈ equationSpace ℂ F, T v ∈ equationSpace ℂ F := by
  intro β L a hb hb' hl hg V
  have hc : 0 < Real.log 2 / 40 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  filter_upwards [real_prime_window, n15BinaryPrimeInvariance hb hb' hl hc hg V] with y hy hprime
  intro κ G _ _ _ F A T hT R M d hR hA hsize hd B _ h ρ hρ upper
  obtain ⟨hcount,hne,hbound⟩ := hy
  exact hprime F A T hT R M d hR hA hsize (primeWindowSet ⌊y⌋₊)
    (by exact_mod_cast hd.trans hcount) hne B h ρ hρ hcount
    (fun p hp => (hbound p hp).2.1) upper

end Q484.Quant
