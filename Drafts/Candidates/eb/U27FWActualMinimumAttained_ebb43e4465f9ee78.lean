import U27FWSaturatedIntegralBasis

open Q484.MovingCompare
open scoped Classical

theorem Q484.Tensor.u27FWActualMinimumAttained :
    (∀ (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ)), 0 < Module.finrank ℚ W →
      ∃ n : ℕ, n+1 = Module.finrank ℚ W ∧
        ∃ v : Module.Basis (Fin (n+1)) ℤ (lattice W),
          let B : ℕ := Finset.univ.sup (fun i => Finset.univ.sup (fun j => ((v i).val j).natAbs))
          1 ≤ B ∧ (∀ i j, ((v i).val j).natAbs ≤ B) ∧
          (∃ i j, ((v i).val j).natAbs = B) ∧
          (∀ (ι : Type*) [Fintype ι] (w : Module.Basis ι ℤ (lattice W)) (H : ℕ),
            (∀ i j, ((w i).val j).natAbs ≤ H) → B ≤ H)) := by
  classical
  intro W hW
  obtain ⟨hr, ⟨b⟩⟩ := Q484.Tensor.u27FWSaturatedIntegralBasis W hW
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hW.ne'
  refine ⟨n, hn.symm, ?_⟩
  let heights : Set ℕ := {H | ∃ w : Module.Basis (Fin (n+1)) ℤ (lattice W),
    ∀ i j, ((w i).val j).natAbs ≤ H}
  have bound (w : Module.Basis (Fin (n+1)) ℤ (lattice W)) (i : Fin (n+1))
      (j : Fin 3 × Fin 3) :
      ((w i).val j).natAbs ≤
        Finset.univ.sup (fun k => Finset.univ.sup (fun l => ((w k).val l).natAbs)) := by
    exact (Finset.le_sup (f := fun l => ((w i).val l).natAbs)
      (Finset.mem_univ j)).trans (Finset.le_sup
        (f := fun k => Finset.univ.sup (fun l => ((w k).val l).natAbs)) (Finset.mem_univ i))
  have hne : heights.Nonempty := by
    let u := b.reindex (finCongr hn)
    exact ⟨_, u, bound u⟩
  obtain ⟨v, hv⟩ := (show ∃ w : Module.Basis (Fin (n+1)) ℤ (lattice W),
    ∀ i j, ((w i).val j).natAbs ≤ sInf heights from Nat.sInf_mem hne)
  refine ⟨v, ?_⟩
  let B := Finset.univ.sup (fun i => Finset.univ.sup (fun j => ((v i).val j).natAbs))
  have hB : B ≤ sInf heights :=
    Finset.sup_le fun i _ => Finset.sup_le fun j _ => hv i j
  refine ⟨?_, bound v, ?_, ?_⟩
  · apply Nat.one_le_iff_ne_zero.mpr
    intro hzero
    apply v.ne_zero 0
    apply Subtype.ext
    funext j
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((bound v 0 j).trans hzero.le))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => Finset.univ.sup (fun j => ((v i).val j).natAbs))
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => ((v i).val j).natAbs)
    exact ⟨i, j, (hi.trans hj).symm⟩
  · intro ι _ w H hw
    have hc : Fintype.card ι = n+1 :=
      (Module.finrank_eq_card_basis w).symm.trans (hr.trans hn)
    let e := Fintype.equivFinOfCardEq hc
    apply hB.trans
    apply Nat.sInf_le
    refine ⟨w.reindex e, ?_⟩
    intro i j
    rw [Module.Basis.reindex_apply]
    exact hw (e.symm i) j
