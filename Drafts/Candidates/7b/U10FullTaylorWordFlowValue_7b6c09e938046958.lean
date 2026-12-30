import Q484.Local.DiscUnique
import Q484.MixedSlots.ThreeGridExpansion
import Q484.HeightComplex.TaylorGenerators
import Q484.Readout.DirectionalJet
import Q484.MixedSlots.ThreeGridPlaceFlowN6

open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical Topology

theorem Q484.Local.u10FullTaylorWordFlowValue :
open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical Topology in
∀ {K F E L Vars ι G : Type} [Field K] [CharZero K] [Field F] [Field E]
    [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] [Fintype Vars] [Fintype ι] {m l : ℕ}
    (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
    (W : Fin l → ι → MvPolynomial (Vars ⊕ ι) K)
    (q x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
    (values : G → ι → F) (π : Equiv.Perm G) (y : G)
    (σ : F →+* L) (u : K →+* E) (φ : E →+* L) (Γ : Vars → E)
    (dir : Vars → L) (δ : ℝ),
    0 < δ →
    let D := zeroWordD (threeGridField B)
    let read := eval₂Hom (eval₂Hom (φ.comp u) (fun i => σ (values (π y) i))) (fun a => φ (Γ a))
    let A := fun (j : Fin l → ℕ) (n : ℕ) => ∑ a : Fin n → Fin m,
      read (threeGridTaylor W
        (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) j) *
        ∏ k : Fin n, dir (slot (a k))
    let T : MvPolynomial (Vars ⊕ ι) K →+* MvPolynomial (Vars ⊕ ι) L := MvPolynomial.map (φ.comp u)
    ∀ (step : MvPolynomial (Vars ⊕ ι) L →+ MvPolynomial (Vars ⊕ ι) L)
      (ev : MvPolynomial (Vars ⊕ ι) L →ₐ[L] L),
      (∀ f g, step (f*g) = step f * g + f * step g) →
      (∀ c : L, step (C c) = 0) →
      (∀ f, ∃ M : ℝ, ∀ r : ℕ, ‖ev (step^[r] f) * (r.factorial : L)⁻¹‖ * δ^r ≤ M) →
      ∀ (t : L) (ξ : Fin l → L) (point : Vars ⊕ ι → L), ‖t‖ < δ →
      (∀ i, HasSum (fun r : ℕ => ev (step^[r] (X i)) * (r.factorial : L)⁻¹ * t^r) (point i)) →
      (∀ r : ℕ, HasSum (fun j : Fin l → ℕ => A j r * ∏ i, ξ i ^ j i)
          (ev (step^[r] (T q)) * (r.factorial : L)⁻¹)) →
      let term := fun p : (Fin l → ℕ) × ℕ => A p.1 p.2 * t ^ p.2 * ∏ i, ξ i ^ p.1 i
      Summable (fun p => ‖term p‖) →
      HasSum term (aeval point (T q)) := by
  intro K F E L Vars ι G _ _ _ _ _ _ _ _ _ m l B W q x slot values π y σ u φ Γ dir δ hδ
  intro D read A T step ev hleib hconst hgauss t ξ point ht hgen hinner term hsum
  obtain ⟨flow, fixed, series⟩ :=
    threeGridPlaceFlowN6 step hleib ev.toRingHom hδ hgauss
  have inside : t ∈ Metric.eball (0 : L) (ENNReal.ofReal δ) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr ht
  have hs (f : MvPolynomial (Vars ⊕ ι) L) :
      HasSum (fun r : ℕ => ev (step^[r] f) * (r.factorial : L)⁻¹ * t^r) (flow t f) := by
    simpa [FormalMultilinearSeries.ofScalars, mul_comm, mul_left_comm, mul_assoc] using
      (series f).hasSum inside
  have he : flow t = (aeval point).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [fixed t _ (hconst c)]
      simp
    · intro i
      exact ((hs (X i)).unique (hgen i)).trans (by simp)
  obtain ⟨s, htotal⟩ := hsum.of_norm
  have swap : HasSum (fun p : ℕ × (Fin l → ℕ) => term (p.2,p.1)) s :=
    (Equiv.prodComm _ _).hasSum_iff.mpr htotal
  have rows (r : ℕ) : HasSum (fun j => term (j,r))
      (ev (step^[r] (T q)) * (r.factorial : L)⁻¹ * t^r) := by
    simpa only [term, mul_right_comm] using (hinner r).mul_right (t^r)
  have eq := (swap.prod_fiberwise rows).unique (hs (T q))
  rw [he] at eq
  exact eq ▸ htotal
