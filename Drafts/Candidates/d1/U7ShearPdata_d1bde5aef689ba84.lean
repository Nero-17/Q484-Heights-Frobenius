import Q484.MixedFull.JetRowCosts
import Q484.MixedFull.ProductJet
import Q484.MixedFull.ProductJetEnvelope
import Q484.Local.WaveShear
import Q484.HeightFull.ChosenEraseRows

namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.Arch NumberField
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem u7ShearPdata : ∀ {F I W V Base Ω : Type} [Field F] [NumberField F] [AddCommGroup I]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype W]
    [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (NumberField.RingOfIntegers Base))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    {d J c : ℕ} {R cost recv arch : ℝ}
    (poly : W → I → (Fin d → ℕ) → MvPolynomial V F)
    (pdata : Q484.Mixed.jetRowCosts q place J (fun u i k m => (poly u i k).coeff m) R c cost recv arch)
    (shift : Ω → Equiv.Perm I) (except : Ω → W → Finset I),
    let op := fun v u => Q484.Local.waveShear (Q484.Mixed.productPerm d J (shift v))
      (Q484.Mixed.productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := Q484.Smooth.JetIndex d J)) ×ˢ except v u
    let kept := fun v u => Q484.HeightGrid.eraseRows (mask v u) (op v u)
    (∀ v u x (k r : Q484.Smooth.JetIndex d J) j,
      kept v u (k,(shift v).symm x) (r,j) =
        if (shift v).symm x ∉ except v u ∧ j = (shift v).symm x ∧ r.val ≤ k.val
        then poly u x (k.val - r.val) else 0) ∧
    ∃ (sample : Finset I) (B : ℕ) (H : ℝ), sample.Nonempty ∧ 0 ≤ H ∧
      Q484.Local.ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      B * Real.log 2 ≤ cost ∧
      ∀ x, Q484.Local.jointEnvelope (K := F)
        (fun z => ∃ v u k j m, (kept v u (k,(shift v).symm x) j).coeff m = z) H := by
  intro F I W V Base Ω _ _ _ _ _ _ _ _ _ _ q _ place _ _ d J c R cost recv arch poly pdata shift except op mask kept
  have read (v : Ω) (u : W) (x : I) (k r : JetIndex d J) (j : I) :
      kept v u (k,(shift v).symm x) (r,j) =
        if (shift v).symm x ∉ except v u ∧ j = (shift v).symm x ∧ r.val ≤ k.val
        then poly u x (k.val - r.val) else 0 := by
    by_cases he : (shift v).symm x ∈ except v u
    · simp [kept, Q484.HeightGrid.eraseRows, mask, he]
    by_cases hj : j = (shift v).symm x
    · subst j
      simp [kept, Q484.HeightGrid.eraseRows, mask, he, op, waveShear, productPerm,
        productJet_blockDiagonal, Matrix.blockDiagonal_apply]
    · have hn : x ≠ shift v j := by
        intro eq
        exact hj ((shift v).injective (by rw [Equiv.apply_symm_apply, eq]))
      simp [kept, Q484.HeightGrid.eraseRows, mask, he, hj, op, waveShear, productPerm,
        productJet_blockDiagonal, Matrix.blockDiagonal_apply, hn]
  refine ⟨read, ?_⟩
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,_,_,_,_,hh,hb,hrow,
    _,_,hA,_,_,haa,hbudget,_,_,hcost,_,_⟩ := pdata
  refine ⟨sample,B,H,hs,hh,hb,?_,?_⟩
  · have h0 : 0 ≤ Hbudget := by
      refine le_trans ?_ (hbudget ∅)
      unfold coefficientCost
      simp only [Finset.sum_empty,zero_add]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (haa v)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 1 ≤ (sample.card.factorial:ℝ)^c :=
      one_le_pow₀ (by exact_mod_cast Nat.factorial_pos sample.card)
    have hn := div_nonneg (Real.log_nonneg h1) hl.le
    refine le_trans ?_ hcost
    apply mul_le_mul_of_nonneg_right _ hl.le
    linarith only [h0, hn, hA]
  · intro x
    apply jointWithZero (hrow x)
    rintro z ⟨v,u,k,⟨r,j⟩,m,rfl⟩
    rw [read]
    split
    · exact Or.inr ⟨u,k.val-r.val,
        (Finset.sum_le_sum (fun i _ => Nat.sub_le (k.val i) (r.val i))).trans k.property.le,m,rfl⟩
    · exact Or.inl (by simp)

end Q484.Mixed
