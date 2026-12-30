import Q484.MixedSlots.ThreeGridExpansion
import Q484.PositiveSection.ZeroDeriv
import Q484.Readout.NodeDerivativePolynomial

open Q484.ChartPhysical Q484.PositiveSection Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 2600000

theorem Q484.ChartPhysical.u10FullTaylorStepBaseChange :
open Q484.ChartPhysical Q484.PositiveSection Q484.Readout MvPolynomial in
open scoped Classical in
∀ {K L Vars ι : Type} [Field K] [Field L] [Fintype Vars] [Fintype ι] {m d : ℕ}
  (φ : K →+* L)
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (q x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars),
  let T : MvPolynomial (Vars ⊕ ι) K →+* MvPolynomial (Vars ⊕ ι) L := MvPolynomial.map φ
  let D := zeroWordD (threeGridField B)
  let D' := zeroWordD (threeGridField (fun i j => T (B i j)))
  let step := fun f : MvPolynomial (Vars ⊕ ι) K =>
    ∑ i : Fin m, x * X (Sum.inl (slot i)) * D i f
  let step' := fun f : MvPolynomial (Vars ⊕ ι) L =>
    ∑ i : Fin m, T x * X (Sum.inl (slot i)) * D' i f
  let Q := fun n : ℕ => C ((n.factorial : K)⁻¹) * step^[n] q
  let Q' := fun n : ℕ => C ((n.factorial : L)⁻¹) * step'^[n] (T q)
  (∀ n : ℕ, T (Q n) = Q' n) ∧
  ∀ (n : ℕ) (j : Fin d → ℕ),
    T (nodeDerivativePolynomial (zeroWordD (threeGridField W)) (Q n) j) =
      nodeDerivativePolynomial (zeroWordD (threeGridField (fun i l => T (W i l)))) (Q' n) j := by
  intro K L Vars ι _ _ _ _ m d φ B W q x slot T D D' step step' Q Q'
  have commute {r : ℕ} (V : Fin r → ι → MvPolynomial (Vars ⊕ ι) K)
      (i : Fin r) (f : MvPolynomial (Vars ⊕ ι) K) :
      T (zeroWordD (threeGridField V) i f) =
        zeroWordD (threeGridField (fun a l => T (V a l))) i (T f) := by
    rw [zeroWordD_apply, zeroWordD_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    have hv : T (threeGridField V i j) = threeGridField (fun a l => T (V a l)) i j := by
      cases j with
      | inl u => exact map_zero T
      | inr u => rfl
    rw [hv]
    unfold T
    rw [pderiv_map]
  have iter (n : ℕ) : T (step^[n] q) = step'^[n] (T q) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' step', ← ih]
      unfold step step' D D'
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, commute]
      unfold T
      rw [map_X]
  have layer (n : ℕ) : T (Q n) = Q' n := by
    unfold Q Q'
    rw [map_mul, iter]
    unfold T
    rw [map_C, map_inv₀, map_natCast]
  refine ⟨layer, ?_⟩
  intro n j
  have word (k : ℕ) (a : Fin k → Fin d) (f : MvPolynomial (Vars ⊕ ι) K) :
      T (wordDeriv (fun i => zeroWordD (threeGridField W) i) a f) =
        wordDeriv (fun i => zeroWordD (threeGridField (fun b l => T (W b l))) i) a (T f) := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      simp only [wordDeriv, ih, commute]
  unfold nodeDerivativePolynomial wordCoefficient
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · rw [map_mul, word, layer]
    unfold T
    rw [map_C, map_inv₀, map_natCast]
  · exact map_zero T
