import Q484.PositiveSection.ZeroReceiveRows
import Q484.MixedFull.PolyFiniteRate

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Division Q484.PositiveSection Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial Q484.Local Q484.Main Q484.TangentBase
open scoped CategoryTheory.MonObj Classical NumberField
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
theorem Q484.PositiveSection.n4PhysicalDiscReceiveRate :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Division Q484.PositiveSection Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial Q484.Local Q484.Main Q484.TangentBase in
open scoped CategoryTheory.MonObj Classical NumberField in
∀ {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (τ : F →ₐ[K] ℂ)
    {U : Type} {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) (A J : ℕ)
    (bits : U → ℕ) (bitsMax d : ℕ) (δ H : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 0 < H)
    (hn : ¬p ∣ N) {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    (ctrl : jetControl E params good ep C H δ) (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root)
    (hdeg : ∀ u, (q u).totalDegree ≤ d)
    (bad : FinitePlace F → Finset (FullGrid (Fin n) N)) (height : ℝ),
    0 < J →
    (∀ (w : ↥(receivingPlaces F place)) x, x ∉ bad w.val → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ ((receivingIndex F place).symm w)) (gridBlock 0 label x j))) →
    let a := fun u => discLetter h C label i e Δ (q u) A J
    jointEnvelope (K := F) (fun z => ∃ u x k, (∑ j, k j) < J ∧ ∃ m, (a u x k).coeff m = z) height →
    let B := ((bitsMax:ℝ)*Real.log 2 + (d:ℝ)*Real.log (max 1 H) + ((A+J:ℕ):ℝ)*Real.log (1/δ)) / Real.log 2
    0 ≤ B ∧
    (∀ (w : ↥(receivingPlaces F place)) u x, x ∉ bad w.val → ∀ k ∈ jetIndices l J, ∀ m,
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        ((a u x k).coeff m)‖ ≤ (2:ℝ)^B) ∧
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s, coefficientCost s b (fun _ => 0) ≤ height / Real.log 2 + B) ∧
      (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) =
        receivingCost p B (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
      ∀ (v : FinitePlace F) u x, x ∉ bad v → ∀ k ∈ jetIndices l J, ∀ m,
        v ((a u x k).coeff m) ≤ (2:ℝ)^b v := by
  intro K F L _ _ _ _ _ _ _ _ _ p _ place _ _ σ hs τ U V E ρ _ n N l _ base h C label i e Δ q A J bits bitsMax d δ H ultra hd hd1 hH hn params good ep ctrl hΔ root hr hb hden hdeg bad height hJ hacc a he B
  let Brecv := (bitsMax:ℝ)*Real.log 2 + (d:ℝ)*Real.log (max 1 H) + ((A+J:ℕ):ℝ)*Real.log (1/δ)
  have hB : 0 ≤ Brecv :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left 1 H))))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hd).mpr hd1)))
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb' : 0 ≤ B := div_nonneg hB hl.le
  have bound (v : ↥(receivingPlaces F place)) (u : U) (x : FullGrid (Fin n) N) (hv : x ∉ bad v.val)
      (j : Fin l → ℕ) (b : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v))
        ((a u x j).coeff b)‖ ≤ (2:ℝ)^B := by
    let t := (receivingIndex F place).symm v
    have hx : ‖σ t ((x.1.val : F) / N)‖ ≤ 1 := by
      rw [hs]
      exact receiveRatio F p place t _ _ hn
    have hrow (keep : chartKeep C 0 label x) (r : Option (Fin n)) (a : ρ) (m : Fin n → ℕ) :
        ‖σ t (sectionJet C Δ (gridBlock 0 label x r) (keep r) (C.coord a) m)‖ *
          δ ^ (∑ z, m z) ≤ max 1 H := by
      exact (discRowGauss ctrl hΔ τ (σ t) 0 label x (hacc v x hv) keep r a m).trans
        (le_max_right 1 H)
    have hq := zeroQReceiving p place σ hs q bits bitsMax root hr hb hden
    have eq : (2:ℝ)^B = Real.exp Brecv := by
      change (2:ℝ)^(Brecv / Real.log 2) = _
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_div_cancel₀ _ hl.ne']
    rw [← hs, eq]
    refine (discLetterCoefficient h C label i e Δ (q u) A J x (σ t).toRingHom ultra
      hd hd1 (le_max_left 1 H) hx hrow (hq t u) j b).trans ?_
    have hHp : 0 < max 1 H := hH.trans_le (le_max_right _ _)
    unfold Brecv
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log hHp, Real.exp_log (by positivity : 0 < 1 / δ),
      one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left 1 H) (hdeg u)) (by positivity)) (by positivity)
  refine ⟨hb',fun v u x hx j _ m => bound v u x hx j m, ?_⟩
  have cut (t : ℕ) : (t < J) = (t ≤ J - 1) := propext (by omega)
  simp only [cut] at he
  obtain ⟨b,b0,bc,br,bf⟩ := Q484.Mixed.polyFiniteRate (J:=J-1) p place a bad height B hb' he
    (fun v u x hx j _ m => bound v u x hx j m)
  refine ⟨b,b0,bc,br,?_⟩
  intro v u x hx j hj m
  have hj' := (mem_jetIndices l J j).mp hj
  exact bf v u x hx j (by omega) m
