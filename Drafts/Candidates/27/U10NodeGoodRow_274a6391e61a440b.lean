import Q484.Criterion.DiscTransferError
open Q484.Readout Q484.Arch Q484.Local MvPolynomial

theorem Q484.Criterion.u10NodeGoodRow :
    ∀ {F L I Y V : Type} [Field F] [NormedField L] [DecidableEq I] {l J : ℕ}
    (S : Finset (Fin l → ℕ)) (hj : ∀ j ∈ S, (∑ u, j u) ≤ J)
    (e : Y ≃ I × ↥S) (Φ : Equiv.Perm I)
    (σ : F →+* L) (v : V → L)
    (a : I → (Fin l → ℕ) → MvPolynomial V F)
    (b : I → (Fin l → ℕ) → F)
    (keep : I → Prop) (bad : Finset Y)
    (hgood : ∀ i ∉ bad, keep (Φ (e i).1))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x, keep (Φ x) → ∀ j, (∑ u, j u) ≤ J →
      ‖MvPolynomial.eval v (MvPolynomial.map σ (a (Φ x) j)) - σ (b x j)‖ ≤ ε),
    ∀ i ∉ bad, ∀ j,
      ‖σ (Q484.Arch.shiftedJet S e 1 b i j) -
        (((Q484.Local.waveShear (Q484.Readout.shiftPerm S e Φ)
          (Q484.Arch.shiftedJet S e 1 a)).map (MvPolynomial.map σ)).map
            (MvPolynomial.eval v)) i j‖ ≤ ε := by
  intro F L I Y V _ _ _ l J S hj e Φ σ v a b keep bad hgood ε hε hclose i hi j
  have shear : waveShear (shiftPerm S e Φ) (shiftedJet S e 1 a) =
      shiftedJet S e 1 (fun x => a (Φ x)) := by
    ext x y
    simp [waveShear, shiftedJet, shiftPerm, Equiv.eq_symm_apply]
  rw [shear, shiftedJet_map_eval]
  have deg : (∑ u, ((e i).2.val - (e j).2.val) u) ≤ J :=
    (Finset.sum_le_sum (fun u _ => Nat.sub_le ((e i).2.val u) ((e j).2.val u))).trans
      (hj _ (e i).2.property)
  simp only [shiftedJet, Matrix.of_apply, Equiv.Perm.one_apply]
  by_cases h : (e i).1 = (e j).1 ∧ (e j).2.val ≤ (e i).2.val
  · simp only [if_pos h]
    have hk := hgood i hi
    rw [h.1] at hk
    rw [norm_sub_rev]
    exact hclose _ hk _ deg
  · simp only [if_neg h, map_zero, sub_self, norm_zero]
    exact hε
