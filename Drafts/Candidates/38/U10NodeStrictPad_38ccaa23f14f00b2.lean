import Q484.MixedFull.OriginalNodeRaw
import Q484.MixedFull.ProductJet

open scoped Classical

theorem Q484.Mixed.u10NodeStrictPad :
    ∀ {F A B I : Type} [Field F] [DecidableEq I] {n d J m : ℕ}
    (a : Q484.Criterion.BoundedAlphabet (A × B) d m → I → (Fin d → ℕ) →
      MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F),
    let Pairs := (A × B) × Q484.CompareFull.BoundedFrequency d m
    let pad := fun u x (j : Fin d → ℕ) => if (∑ t, j t) < J then a u x j else 0
    let raw := fun u => Q484.Mixed.productJet J
      (fun x j => Q484.PositiveSection.zeroSpecialize (a u x j))
    (∀ u, Q484.Mixed.productJet J
      (fun x j => Q484.PositiveSection.zeroSpecialize (pad u x j)) = raw u) ∧
    ∀ (x : I) (P : F → Prop), P 0 →
      (∀ u (k t : Q484.Smooth.JetIndex d J) b, P ((raw u (k,x) (t,x)).coeff b)) →
      ∀ (w : Pairs) (j : Fin d → ℕ), (∑ t, j t) ≤ J → ∀ b,
        P ((Q484.PositiveSection.zeroSpecialize (pad (Q484.Mixed.nodeDigit w) x j)).coeff b) := by
  intro F A B I _ _ n d J m a Pairs pad raw
  constructor
  · intro u
    apply Matrix.ext
    intro y x
    simp only [raw, Q484.Mixed.productJet, Q484.Arch.shiftedJet, Matrix.of_apply]
    split
    · have hlt : (∑ t, (y.1.val - x.1.val) t) < J :=
        lt_of_le_of_lt (Finset.sum_le_sum (fun t _ => Nat.sub_le (y.1.val t) (x.1.val t)))
          y.1.property
      change Q484.PositiveSection.zeroSpecialize (pad u x.2 (y.1.val - x.1.val)) =
        Q484.PositiveSection.zeroSpecialize (a u x.2 (y.1.val - x.1.val))
      simp only [pad, if_pos hlt]
    · rfl
  · intro x P hz hdiag w j hj b
    by_cases h : (∑ t, j t) < J
    · have hzj : (∑ _t : Fin d, (0 : ℕ)) < J := by
        simpa using (lt_of_le_of_lt (Nat.zero_le _) h)
      let col : Q484.Smooth.JetIndex d J := ⟨0, by simpa [Q484.Smooth.jetDegree] using hzj⟩
      have e := hdiag (Q484.Mixed.nodeDigit w) ⟨j,h⟩ col b
      have hgate :
          (Q484.Smooth.globalJetOrder I d J (⟨j,h⟩,x)).1 =
            (1 : Equiv.Perm I) (Q484.Smooth.globalJetOrder I d J (col,x)).1 ∧
          (Q484.Smooth.globalJetOrder I d J (col,x)).2.val ≤
            (Q484.Smooth.globalJetOrder I d J (⟨j,h⟩,x)).2.val :=
        ⟨rfl, fun t => Nat.zero_le (j t)⟩
      simp only [raw, Q484.Mixed.productJet, Q484.Arch.shiftedJet, Matrix.of_apply,
        if_pos hgate] at e
      change P ((Q484.PositiveSection.zeroSpecialize
        (a (Q484.Mixed.nodeDigit w) x (j - (0 : Fin d → ℕ)))).coeff b) at e
      have hsub : j - (0 : Fin d → ℕ) = j := by
        funext t
        exact Nat.sub_zero (j t)
      rw [hsub] at e
      simpa only [pad, if_pos h] using e
    · simpa [pad, h] using hz
