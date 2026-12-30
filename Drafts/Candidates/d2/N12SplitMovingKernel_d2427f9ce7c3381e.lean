import Q484.JointCrystal.ManyNodeSplitMap
import Q484.HeightFull.SameCurveAugment
open Q484 Q484.Height Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal Q484.JointCrystal Q484.FourierCut Matrix
open scoped Classical Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384
theorem Q484.HeightGrid.splitMovingKernelN12 :
∀ {d : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (χ q : ∀ i : I ⊕ (Bool × Fin 2), Labels (upperMarks (I := I)) i → ℂ),
    let A := algebraicMatrix ((modeColumns I).trans f) χ q
      (manyNodeSplitPeriods f Ω₀ Ω b γ) (columnFlip ∘ f.symm)
    let W := (modeTau⁻¹ • A).submatrix f f
    ∀ x : Col I (PairIndex I) → ℂ, x ∘ selectCol = 0 → (W *ᵥ x) ∘ selectCol = 0 := by
  intro d I _ _ _ _ _ f Ω₀ Ω b γ χ q A W x hx
  let e := (modeColumns I).trans f
  let P := manyNodeSplitPeriods f Ω₀ Ω b γ
  let v := x ∘ f.symm
  let y := flipLabel (columnFlip ∘ f.symm) v
  have hy (i : SingleCol I (PairIndex I)) : y (f (selectCol i)) = 0 := by
    have h : x (selectCol i) = 0 := congrFun hx i
    simp [y,flipLabel,v,h]
  have ys : y (f .scalar) = 0 := hy (.inl ())
  have yl (i : I) (t : Fin 2) : y (f (.log i t)) = 0 := hy (.inr (.inl (.inl (i,t))))
  have yc (p : PairIndex I) : y (f (.center p)) = 0 := hy (.inr (.inl (.inr p)))
  have yf (t j : Fin 2) : y (f (.fixed t j)) = 0 := hy (.inr (.inr (t,j)))
  have ps : (P *ᵥ y) (f .scalar) = 0 := by
    have h : (fullPeriods f Ω b γ *ᵥ y) (e none) = 0 := by
      unfold fullPeriods
      rw [analytic_apply]
      exact ys
    change (fullPeriods f Ω b γ *ᵥ y) (f .scalar) = 0 at h
    simpa only [P,manyNodeSplitPeriods,Matrix.mulVec,dotProduct,Matrix.of_apply,f.symm_apply_apply] using h
  have pl (i : I) (t : Fin 2) : (P *ᵥ y) (f (.log i t)) = 0 := by
    have h : (fullPeriods f Ω b γ *ᵥ y) (logIndex e (.inl i) t) = 0 := by
      unfold fullPeriods
      rw [analytic_log]
      change pureExtend b (.inl i) t * y (f .scalar) + (Ω *ᵥ (fun r => y (f (.log i r)))) t = 0
      simp [ys,yl,Matrix.mulVec,dotProduct]
    change (fullPeriods f Ω b γ *ᵥ y) (f (.log i t)) = 0 at h
    simpa only [P,manyNodeSplitPeriods,Matrix.mulVec,dotProduct,Matrix.of_apply,f.symm_apply_apply] using h
  have pf (t j : Fin 2) : (P *ᵥ y) (f (.fixed t j)) = 0 := by
    have h : (fullPeriods f Ω₀ b γ *ᵥ y) (logIndex e (.inr (false,j)) t) = 0 := by
      unfold fullPeriods
      rw [analytic_log]
      change pureExtend b (.inr (false,j)) t * y (f .scalar) + (Ω₀ *ᵥ (fun r => y (f (.fixed r j)))) t = 0
      simp [ys,yf,Matrix.mulVec,dotProduct]
    change (fullPeriods f Ω₀ b γ *ᵥ y) (f (.fixed t j)) = 0 at h
    simpa only [P,manyNodeSplitPeriods,Matrix.mulVec,dotProduct,Matrix.of_apply,f.symm_apply_apply] using h
  have pc (p : PairIndex I) : (P *ᵥ y) (f (.center p)) = 0 := by
    rcases p with ⟨⟨i,j⟩,hij⟩
    have h : (fullPeriods f Ω b γ *ᵥ y) (centerIndex e (.inl i) ⟨j,hij⟩) = 0 := by
      unfold fullPeriods
      rw [analytic_center]
      change centerExtend γ (.inl i) ⟨j,hij⟩ * y (f .scalar) + modeTau * y (f (.center ⟨(i,j),hij⟩)) = 0
      rw [ys,yc,mul_zero,mul_zero,add_zero]
    change (fullPeriods f Ω b γ *ᵥ y) (f (.center ⟨(i,j),hij⟩)) = 0 at h
    simpa only [P,manyNodeSplitPeriods,Matrix.mulVec,dotProduct,Matrix.of_apply,f.symm_apply_apply] using h
  have ha (i : SingleCol I (PairIndex I)) : (A *ᵥ v) (f (selectCol i)) = 0 := by
    have he := algebraic_apply e χ q P (columnFlip ∘ f.symm) v
    rcases i with (_ | ((⟨l,t⟩ | ⟨⟨l,j⟩,h⟩) | ⟨t,j⟩))
    · exact (he none).trans ps
    · exact (he (some (.inl (.inl l,t)))).trans (pl l t)
    · refine (he (some (.inr ⟨.inl l,⟨j,h⟩⟩))).trans ?_
      change (P *ᵥ y) (f (.center ⟨(l,j),h⟩)) + χ (.inl l) ⟨j,h⟩ * (P *ᵥ y) (f (.log l 0)) -
        q (.inl l) ⟨j,h⟩ * (P *ᵥ y) (f (.log l 1)) = 0
      rw [pc,pl,pl,mul_zero,mul_zero,add_zero,sub_zero]
    · exact (he (some (.inl (.inr (false,j),t)))).trans (pf t j)
  funext i
  change (W *ᵥ x) (selectCol i) = 0
  have hu : (W *ᵥ x) (selectCol i) = ((modeTau⁻¹ • A) *ᵥ v) (f (selectCol i)) := by
    simpa only [W,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,v,Function.comp_apply,f.symm_apply_apply] using
      (Equiv.sum_comp f (fun k => (modeTau⁻¹ • A) (f (selectCol i)) k * v k))
  rw [hu,Matrix.smul_mulVec,Pi.smul_apply,ha,smul_zero]
