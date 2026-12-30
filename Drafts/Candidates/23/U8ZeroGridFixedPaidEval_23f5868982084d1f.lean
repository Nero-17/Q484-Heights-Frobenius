import Q484.PositiveSection.ZeroGridEval

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.Division Q484.Local
set_option maxHeartbeats 2000000


theorem u8ZeroGridFixedPaidEval {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    {J : Type*} (P : J → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (d height : ℕ) (H B : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (recv : Finset (FinitePlace F))
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (Q : fieldRows E.total F) (good : FinitePlace F → FullGrid (Fin n) N → Prop)
    (weight paid : FinitePlace F → ℝ)
    (hpaid : ∀ v, 0 ≤ paid v) (hbudget : ∀ q, coefficientCost q paid (fun _ => 0) ≤ B)
    (hboth : ∀ v, weight v ≤ paid v)
    (hratio : ∀ (v : FinitePlace F) (t : ℕ), v ((t : F) / N) ≤ Real.exp (paid v))
    (hval : ∀ (s : Bool) v, v ∉ recv → ∀ (y : FullGrid (Fin n) N),
      good v (if s then ((0 : Fin N), y.2) else y) →
      ∀ (h : chartKeep C (if s then 0 else Q) label y) j t,
        v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left (h j)) ≤ Real.exp (weight v))
    (ha : ∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height)
    (family : FullGrid (Fin n) N → F → Prop)
    (he : ∀ x z, family x z → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z) :
    (∀ v ∉ recv, ∀ y, good v y → ∀ (h : chartKeep C Q label y) j t,
      v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤ Real.exp (paid v)) ∧
    (∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N), good v ((0 : Fin N),x.2) →
      ∀ i, v (zeroTupleCoord C label x i) ≤ Real.exp (paid v)) ∧
    ∃ (u : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ u v) ∧ (∀ w, 0 ≤ b w) ∧ (∀ q, coefficientCost q u b ≤ H) ∧
      let L := Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
      let a := fun w => b w + height * Real.log N * d + L
      (∀ w, 0 ≤ a w) ∧ (∀ v, 0 ≤ u v + paid v * d) ∧
      (∀ q, coefficientCost q (fun v => u v + paid v * d) a ≤ H + (B + height * Real.log N) * d + L) ∧
      (∀ w x, arch w x → ∀ z, family x z → ‖w.embedding z‖ ≤ Real.exp (a w)) ∧
      ∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N), good v ((0 : Fin N),x.2) →
        ∀ z, family x z → v z ≤ Real.exp (u v + paid v * d) := by
  classical
  have hz (v : FinitePlace F) (hv : v ∉ recv) (x : FullGrid (Fin n) N)
      (hx : good v ((0 : Fin N),x.2)) :
      ∀ i, v (zeroTupleCoord C label x i) ≤ Real.exp (paid v) := by
    apply zeroTupleCoordFinite C label x v (Real.exp_pos _).le (hratio v x.1.val)
    intro h j u
    exact (hval true v hv x hx h j u).trans (Real.exp_le_exp.mpr (hboth v))
  refine ⟨?_, hz, ?_⟩
  · intro v hv y hy h j t
    exact (hval false v hv y hy h j t).trans (Real.exp_le_exp.mpr (hboth v))
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have ha' (w : InfinitePlace F) (x) (hx : arch w x) (i) :
      ‖w.embedding (zeroTupleCoord C label x i)‖ ≤ Real.exp (height * Real.log N) := by
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hN)]
    exact (zeroTupleCoordArch C label x w.embedding i).trans (ha w x hx)
  obtain ⟨u,b,hu,hb₀,hc₀,run⟩ := zeroJetEval P d H hd hc
  let A₀ := (height : ℝ) * Real.log N
  have hA : 0 ≤ A₀ := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN)
  let L := Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
  have hL : 0 ≤ L := Real.log_nonneg (one_le_pow₀ (by simp))
  refine ⟨u,b,hu,hb₀,hc₀,fun w => add_nonneg (add_nonneg (hb₀ w) (mul_nonneg hA (by positivity))) hL,
    fun v => add_nonneg (hu v) (mul_nonneg (hpaid v) (by positivity)), ?_, ?_, ?_⟩
  · intro q
    have hs : coefficientCost q paid (fun _ => A₀) ≤ B + A₀ := by
      have h := hbudget q
      simp only [coefficientCost, mul_zero, Finset.sum_const_zero, add_zero] at h
      simp only [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul]
      exact add_le_add h le_rfl
    have hscale : coefficientCost q (fun v => paid v * d) (fun _ => A₀ * d) =
        coefficientCost q paid (fun _ => A₀) * d := by
      simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc]
    have hh : coefficientCost q (fun v => u v + paid v * d)
        (fun w => b w + A₀ * d + L) =
        coefficientCost q u b + coefficientCost q paid (fun _ => A₀) * d + L := by
      rw [← hscale, ← coefficientCost_add]
      simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        infinite_weight_normalized, one_mul, add_assoc]
    change coefficientCost q (fun v => u v + paid v * d) (fun w => b w + A₀ * d + L) ≤ H + (B + A₀) * d + L
    rw [hh]
    exact add_le_add (add_le_add (hc₀ q) (mul_le_mul_of_nonneg_right hs (by positivity))) le_rfl
  · intro w x hx z hz₁
    rcases he x z hz₁ with rfl | ⟨j,rfl⟩
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
    · have h := (run (zeroTupleCoord C label x)).2.2 w.embedding A₀ hA (ha' w x hx) j
      simpa only [InfinitePlace.mk_embedding] using h
  · intro v hv x hx z hz₁
    rcases he x z hz₁ with rfl | ⟨j,rfl⟩
    · rw [map_zero]
      exact (Real.exp_pos _).le
    · exact (run (zeroTupleCoord C label x)).2.1 v (paid v) (hpaid v) (hz v hv x hx) j

end Q484.PositiveSection
