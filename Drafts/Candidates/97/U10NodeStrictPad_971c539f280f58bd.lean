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
    simp only [raw, Q484.Mixed.productJet, Q484.Arch.shiftedJet, Matrix.of_apply,
      Q484.Smooth.globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
    have hlt : (∑ t, (y.1.val - x.1.val) t) < J :=
      lt_of_le_of_lt (Finset.sum_le_sum (fun t _ => Nat.sub_le (y.1.val t) (x.1.val t)))
        y.1.property
    by_cases hgate : y.2 = x.2 ∧ x.1.val ≤ y.1.val
    · rw [if_pos hgate, if_pos hgate]
      exact congrArg Q484.PositiveSection.zeroSpecialize (if_pos hlt)
    · rw [if_neg hgate, if_neg hgate]
  · intro x P hz hdiag w j hj b
    by_cases h : (∑ t, j t) < J
    · have hzj : (∑ _t : Fin d, (0 : ℕ)) < J := by
        simpa using (lt_of_le_of_lt (Nat.zero_le _) h)
      let col : Q484.Smooth.JetIndex d J := ⟨0, by simpa [Q484.Smooth.jetDegree] using hzj⟩
      have e := hdiag (Q484.Mixed.nodeDigit w) ⟨j,h⟩ col b
      simpa [raw, Q484.Mixed.productJet, Q484.Arch.shiftedJet,
        Q484.Smooth.globalJetOrder, col, pad, h, show (0 : Fin d → ℕ) ≤ j from
          fun t => Nat.zero_le (j t)] using e
    · simpa [pad, h] using hz
