import Q484.TraceFull.OnePlace
import Q484.TraceFull.Weighted
import Q484.TraceFull.Joint
import Q484.TraceFull.Cost
import RankN10SamplePower48

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

set_option maxHeartbeats 7000000 in
theorem n10SampleTrace49 :
    ∀ {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → U) × (Fin t → V)) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → U) × (Fin t → V)) → F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (sample : ↥places → L → Matrix U V F) (H : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (sample v i r s))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i r s)‖) ≤ H)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ H)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, sample v i (r k) (s k))
    (cost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * H ≤ P * R ^ (B - 1))
    (coord : U → V → Z →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s,
      coord r s (X v.val i σ) = σ (sample v i r s))
    (frobenius : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ =
      ‖(WithLp.toLp 2 (fun j : U × V => coord j.1 j.2 (X v i σ)) :
        EuclideanSpace ℂ (U × V))‖)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) +
      (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H) ≤ P * R ^ (B - 1))
    (D : ℝ) (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (he : ∀ v ∈ places, ∀ i σ, good v i σ →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D))) ,
    (∀ (v : ↥places) i (m : Ideal (𝓞 F)), m.IsMaximal → ∀ x ∈ den v i ^ t,
      ∀ u : 𝓞 F, u ∉ m → algebraMap (𝓞 F) F x / algebraMap (𝓞 F) F u ∈
        sampleDenominator (nodeRing F m) (T v.val i)) ∧
    ∃ lift : Ideal (𝓞 F) → L → F,
      (∀ j, ∃ n : ℤ, (Algebra.trace ℚ F
        (rawTraceArray places (fun _ => Finset.univ) ξ A lift T j) : ℝ) = 2 ^ q * (n : ℝ)) ∧
      (∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) -
        ∑ σ ∈ Finset.univ.filter (good v i), σ (lift v i) • sampleTensorFrob coord t (Y v i σ)‖ ≤
          discTraceError P R B C D) ∧
      ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  intro F U V L _ _ _ _ _ _ _ Z _ _ fw q t places hs ξ A T c res out P R B C hp hr
    good hconj hweight sample H den hneD clear height hH ht cost coord hc X site frobenius hsize D Y he
  have log2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have samp (v : ↥places) (i : L) := joint_sample (sample v i) (den v i) (hneD v i)
    (clear v i) H (height v i) (hH v i)
    (fun σ => WithLp.toLp 2 (fun j : U × V => coord j.1 j.2 (X v.val i σ))) (site v i)
  have hdisc := grid_disc_bound q t places sample T (fun _ _ => H * Real.log 2)
    (P * R ^ (B - 1)) (fun v i => (samp v i).1) ht
    (fun _ _ => by simpa only [mul_div_cancel_right₀ _ log2] using cost)
  let M := Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H
  have hm : 0 ≤ M := by unfold M; positivity
  have hx : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ ≤ M := by
    intro v hv i σ
    rw [frobenius v hv i σ]
    exact (samp ⟨v,hv⟩ i).2 σ
  have hsite : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) r s,
      σ (T v i (r,s)) = ∏ k : Fin t, coord (r k) (s k) (X v i σ) := by
    intro v hv i σ r s
    let w : ↥places := ⟨v,hv⟩
    change σ (T w.val i (r,s)) = _
    rw [ht w i r s, map_prod]
    exact Finset.prod_congr rfl (fun k _ => (site w i σ (r k) (s k)).symm)
  have hr' : 0 < R := by linarith
  have hδ : (2 : ℝ) ^ (-(P * R ^ D)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  let valid := fun v i (z : F) =>
    ‖rawVector z (T v i) -
      ∑ σ ∈ Finset.univ.filter (good v i), σ z • sampleTensorFrob coord t (Y v i σ)‖ ≤
        discTraceError P R B C D ∧
    ∀ σ ∈ Finset.univ.filter (good v i), ‖σ z‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2))
  have sel : ∀ v ∈ places, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q (nodeRing F) (T v i) ∧
      valid v i z := by
    intro v hv i a
    obtain ⟨bad,budget⟩ := sampleBounds (good v i) (X v i)
      (Fintype.card ((Fin t → U) × (Fin t → V))) t P R B D M _ hm (hx v hv i)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(P * R ^ D))) le_rfl hsize
    exact discSampleWeighted q t (nodeRing F) (T v i) (good v i) (hconj v hv i)
      P R B C D _ hp hr (hweight v hv i) le_rfl (fun m _ => nodeRing_mem F m)
      (discCover_of_fw fw) (hdisc v hv i) coord hc (X v i) (Y v i) (hsite v hv i)
      (by positivity) hδ (fun σ h => he v hv i σ (Finset.mem_filter.mp h).2) bad budget a
  obtain ⟨inclusion,lift,hzero,hcong,hvalid⟩ := n10SamplePower48 q t ξ places hs
    sample den hneD clear T ht valid sel c
  refine ⟨inclusion, ?_⟩
  let data : SmallLocalData (0 : F) F ((Fin t → U) × (Fin t → V)) q (nodeRing F) := {
    L := L
    s := places
    samples := fun _ => Finset.univ
    ξ := ξ
    A := A
    lift := lift
    T := T
    c := c
    D := fun m v i => sampleDenominator (nodeRing F m) (T v i)
    hden := fun _ _ _ _ _ _ _ hb j => hb j
    hzero := fun m hm v hv hne i _ => hzero m hm v hv hne i
    hcong := fun m hs hm i _ => hcong m hs hm i
    hres := fun _ => res
    residual := res
    hout := out }
  exact ⟨lift,fun j => traceFromLocalRings q _ _ (nodeRing_frac F) (data.unconditional j),
    fun v hv i => (hvalid v hv i).1,fun v hv i => (hvalid v hv i).2⟩

end Q484.TraceFull
