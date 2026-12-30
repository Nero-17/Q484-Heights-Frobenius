import JPackStoppedFinite
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)


theorem finite_of_reduced_equations
    {h : ℕ} (R : Form σ h) (z : σ → Fin 5 → ℤ)
    {J D : Type} (F : Frame ℂ) (hF : F.det ≠ 0)
    (v : J → Words σ h → ℤ) (a : D → Words σ h → ℤ)
    (initial : pairColumn h F (fun _ : σ => F) ∈
      Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (kill : ∀ j, R (fun i => (v j i : ℂ)) = 0)
    (eqs : ∀ y, y ∈ Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))) ↔
      ∀ t, ∑ i, (a t i : ℂ) * y i = 0)
    (S : Finset ℕ) (prime : ∀ r ∈ S, Nat.Prime r)
    (good : ∀ r, ∀ hr : r ∈ S, GoodPlace d ⟨r,prime r hr⟩)
    (reduced : ∀ r ∈ S, ∀ y : Words σ h → ZMod r,
      y ∈ Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r))) ↔
      ∀ t, ∑ i, (a t i : ZMod r) * y i = 0)
    (ann : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J) (t : D),
      ∑ i, (a t i : ZMod r) * tateTensor d ⟨r,prime r hr⟩ g
        (fun l => (v j l : ZMod r)) i = 0)
    (m u b e : ℕ) (card : Fintype.card (Words σ h) ≤ 2^m)
    (ha : ∀ t i, |a t i| ≤ 2^u) (hv : ∀ j l, |v j l| ≤ 2^b)
    (entry : ∀ (s : σ) (i l : Letter σ),
      |wholeBlock (oneFactor s (intWord (z s))) i l| ≤ 2^e)
    (size : 2*m + u + b + e*h < S.card)
    {p : MvPolynomial (Empty ⊕ Slots σ) ℚ}
    (read : ∀ (U : Frame ℂ) (V : σ → Frame ℂ), U.det ≠ 0 →
      R (pairColumn h U V) =
        U.det ^ h * aeval (manyEntries Empty.elim (fun i => U⁻¹ * V i)) p) :
    Nonempty (ManyFiniteData σ p z) := by
  refine finite_of_tensor_coefficients d R z F hF v a initial kill eqs S prime good ?_
    (2^u) (2^b) (2^(e*h)) (by positivity) (by positivity) ha hv ?_ ?_ read
  · intro r hr g j
    have hm := (reduced r hr _).mpr (ann r hr g j)
    rw [← Finsupp.range_linearCombination] at hm
    obtain ⟨c,hc⟩ := hm
    refine ⟨c,fun i => ?_⟩
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul] using congrFun hc.symm i
  · intro s i l
    unfold wordBlock
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _t : Fin h, (2 : ℤ)^e :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun t _ => entry s (i t) (l t))
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
  · have hc : (Fintype.card (Words σ h) : ℤ) ≤ (2 : ℤ)^m := by exact_mod_cast card
    have hsq := pow_le_pow_left₀ (by positivity) hc 2
    calc
      _ ≤ ((2 : ℤ)^m)^2 * 2^u * 2^b * 2^(e*h) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℤ)^(2*m+u+b+e*h) := by
        rw [← pow_mul,Nat.mul_comm m 2,← pow_add,← pow_add,← pow_add]
      _ < _ := pow_lt_pow_right₀ (by norm_num) size

end
end Q484.CrystalFull
