import Q484.HeightComplex.ModeJet
open Q484 Q484.Mixed Q484.CompareFull Q484.FourierCut
open scoped Matrix Classical
set_option maxHeartbeats 14000000
theorem Q484.Height.singleZeroExtendActionN12 :
∀ {D d m N : ℕ} [NeZero N] (π : Fin D → Fin d) (s : Fin d → Fin D)
    (hs : Function.LeftInverse π s) (H : Matrix (Fin D) (Fin D) ℂ)
    (w : BoundedFrequency d m) (y : Fin d → ZMod N),
    let u := fun i => if s (π i) = i then w.val (π i) else (0 : ℤ)
    let K := Matrix.of fun a b => ∑ i : Fin D, if π i = a then H i (s b) else 0
    (∀ i, (u i).natAbs ≤ m) ∧
    realPhase (gridPoint (residuePoint (y ∘ π))) (-u) =
      realPhase (gridPoint (residuePoint y)) (-w.val) ∧
    ∀ a, (K *ᵥ (fun b => -(w.val b : ℂ))) a =
      ∑ i : Fin D, if π i = a then (H *ᵥ (fun j => -(u j : ℂ))) i else 0 := by
  intro D d m N _ π s hs H w y u K
  have restrictSum {R : Type} [AddCommMonoid R] (f : Fin D → R)
      (hz : ∀ i, s (π i) ≠ i → f i = 0) :
      ∑ i, f i = ∑ b, f (s b) := by
    calc
      _ = ∑ i ∈ Finset.univ.image s, f i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        exact hz i (fun e => hi (Finset.mem_image.mpr ⟨π i,Finset.mem_univ _,e⟩))
      _ = _ := Finset.sum_image (fun _ _ _ _ h => hs.injective h)
  have hu (b : Fin d) : u (s b) = w.val b := by simp [u,hs b]
  refine ⟨?_,?_,?_⟩
  · intro i
    dsimp only [u]
    split
    · exact w.property _
    · simp
  · rw [realPhase_eq_exp,realPhase_eq_exp]
    have hsum : (∑ i, ((-u) i : ℝ) * gridPoint (residuePoint (y ∘ π)) i) =
        ∑ b, ((-w.val) b : ℝ) * gridPoint (residuePoint y) b := by
      rw [restrictSum (fun i => ((-u) i : ℝ) * gridPoint (residuePoint (y ∘ π)) i)
        (fun i hi => by simp [u,hi])]
      exact Finset.sum_congr rfl (fun b _ => by simp [hu,gridPoint,residuePoint,hs b])
    unfold phaseZ
    rw [hsum]
  · intro a
    have hrow (i : Fin D) : (H *ᵥ (fun j => -(u j : ℂ))) i =
        ∑ b, H i (s b) * -(w.val b : ℂ) := by
      change (∑ j, H i j * -(u j : ℂ)) = _
      rw [restrictSum (fun j => H i j * -(u j : ℂ)) (fun j hj => by simp [u,hj])]
      simp only [hu]
    change (∑ b, K a b * -(w.val b : ℂ)) = _
    simp only [K,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : π i = a <;> simp [hi,hrow]
