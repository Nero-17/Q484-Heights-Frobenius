import Q484.MixedFull.JetRowCosts
import Q484.Arch.GridEvaluation
import Q484.MixedFull.ProductJetEnvelope

namespace Q484.Mixed

theorem u7PdataRead : ∀ {F I W V Base : Type} [Field F] [NumberField F] [AddCommGroup I]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype W]
    [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (NumberField.RingOfIntegers Base))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    {d J c : ℕ} {R cost recv arch : ℝ}
    (poly : W → I → (Fin d → ℕ) → MvPolynomial V F)
    (pdata : Q484.Mixed.jetRowCosts q place J (fun u i k m => (poly u i k).coeff m) R c cost recv arch)
    (S : Finset (Fin d → ℕ)) (hS : ∀ k : ↥S, (∑ j, k.val j) ≤ J),
    let raw := fun u => Q484.Arch.polyGridJet S (poly u)
    (∀ u i (k r : ↥S) (m : V →₀ ℕ), (raw u (i,k) (i,r)).coeff m ≠ 0 →
      r.val ≤ k.val ∧ (∑ j, (k.val - r.val) j) ≤ J ∧
      (raw u (i,k) (i,r)).coeff m = (poly u i (k.val - r.val)).coeff m) ∧
    ∃ (sample : Finset I) (B : ℕ) (H : ℝ), sample.Nonempty ∧ 0 ≤ H ∧
      Q484.Local.ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
      ∀ i, Q484.Local.jointEnvelope (K := F)
        (fun z => ∃ u k r m, (raw u (i,k) (i,r)).coeff m = z) H := by
  classical
  intro F I W V Base _ _ _ _ _ _ _ _ _ _ q _ place _ _ d J c R cost recv arch poly pdata S hS raw
  have read (u : W) (i : I) (k r : ↥S) (m : V →₀ ℕ)
      (hn : (raw u (i,k) (i,r)).coeff m ≠ 0) :
      r.val ≤ k.val ∧ (∑ j, (k.val - r.val) j) ≤ J ∧
      (raw u (i,k) (i,r)).coeff m = (poly u i (k.val - r.val)).coeff m := by
    by_cases hr : r ≤ k
    · refine ⟨hr, ?_, ?_⟩
      · exact (Finset.sum_le_sum (fun j _ => Nat.sub_le (k.val j) (r.val j))).trans (hS k)
      · simp [raw, Q484.Arch.polyGridJet, hr]
    · simp [raw, Q484.Arch.polyGridJet, hr] at hn
  refine ⟨read, ?_⟩
  obtain ⟨sample, p, B, bad, badInf, H, b, aa, A, Hbudget, recvHeight, aMax,
    hs, _, _, _, _, hh, hb, hrow, _⟩ := pdata
  refine ⟨sample, B, H, hs, hh, hb, ?_⟩
  intro i
  apply Q484.Mixed.jointWithZero (hrow i)
  rintro z ⟨u, k, r, m, rfl⟩
  by_cases hz : (raw u (i,k) (i,r)).coeff m = 0
  · exact Or.inl hz
  obtain ⟨_, hdeg, heq⟩ := read u i k r m hz
  exact Or.inr ⟨u, k.val - r.val, hdeg, m, heq.symm⟩

end Q484.Mixed
