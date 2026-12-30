import N12SingleDividedPowerFiber
import N12SingleZeroExtendAction
import Q484.HeightFull.Rank61SingleLabelBound
open Q484 Q484.Height Q484.HeightGrid Q484.Readout Q484.FourierCut Q484.Mixed Q484.CompareFull
open scoped Matrix Classical
set_option maxHeartbeats 14000000
theorem Q484.Height.singleModeFiberRowN12 :
∀ {D d m N J : ℕ} [NeZero N] {F : Type} [Field F]
    (π : Fin D → Fin d) (s : Fin d → Fin D) (hs : Function.LeftInverse π s)
    (H : Matrix (Fin D) (Fin D) ℂ) (w : BoundedFrequency d m) (y : Fin d → ZMod N)
    (τ : F →+* ℂ) (a : (Fin D → ℕ) → F) (δ ε : ℝ) (hδ : 0 ≤ δ)
    (budget : ((J : ℝ)^D) * δ ≤ ε),
    let u := fun i => if s (π i) = i then w.val (π i) else (0 : ℤ)
    let K := Matrix.of fun x z => ∑ i : Fin D, if π i = x then H i (s z) else 0
    ∀ hu : ∀ i, (u i).natAbs ≤ m,
    (∀ l, (∑ i, l i) < J → ‖τ (a l) - hpMode H (m := m) ⟨u,hu⟩ (y ∘ π) l‖ ≤ δ) →
    ∀ k, (∑ i, k i) < J →
      ‖τ (∑ l ∈ rank61Labels D (∑ i, k i) with rank61Push π l = k, a l) -
        hpMode K w y k‖ ≤ ε := by
  intro D d m N J _ F _ π s hs H w y τ a δ ε hδ budget u K hu h k hk
  obtain ⟨_,hp,hv⟩ := singleZeroExtendActionN12 π s hs H w y
  let v := H *ᵥ (fun i => -(u i : ℂ))
  let L := (rank61Labels D (∑ i, k i)).filter (fun l => rank61Push π l = k)
  have mode : hpMode K w y k = ∑ l ∈ L, hpMode H (m := m) ⟨u,hu⟩ (y ∘ π) l := by
    unfold hpMode
    change realPhase (gridPoint (residuePoint y)) (-w.val) *
      (∏ i, (K *ᵥ (fun j => -(w.val j : ℂ))) i ^ k i / ((k i).factorial : ℂ)) =
      ∑ l ∈ L, realPhase (gridPoint (residuePoint (y ∘ π))) (-u) *
        ∏ j, v j ^ l j / ((l j).factorial : ℂ)
    dsimp only [L]
    rw [← Finset.mul_sum, hp, ← singleDividedPowerFiberN12 π v k]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => by rw [hv i])
  have hc : L.card ≤ J^D := by
    have hj : 0 < J := by omega
    simpa only [Nat.sub_add_cancel hj] using rank61SingleLabelBound π k (J-1) (by omega)
  rw [mode]
  dsimp only [L]
  rw [map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ L, δ := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
      apply h
      rw [← hx,wordIndex_sum]
      exact hk
    _ = (L.card : ℝ) * δ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ε := (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (L.card : ℝ) ≤ (J : ℝ)^D) hδ).trans budget
