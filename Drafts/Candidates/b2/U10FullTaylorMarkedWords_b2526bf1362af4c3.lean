import Q484.MixedSlots.ThreeGridExpansion
import Q484.HeightComplex.TaylorGenerators
import Q484.Readout.DirectionalJet

open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 2800000
theorem Q484.ChartPhysical.u10FullTaylorMarkedWords :
open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical in
∀ {K Vars ι : Type} [Field K] [CharZero K] [Fintype Vars] [Fintype ι] {m : ℕ}
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (q x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars),
  let D := zeroWordD (threeGridField B)
  (∀ i, D i x = 0) →
  let step := fun f : MvPolynomial (Vars ⊕ ι) K =>
    ∑ i : Fin m, x * X (Sum.inl (slot i)) * D i f
  ∀ n : ℕ, C ((n.factorial : K)⁻¹) * step^[n] q =
    ∑ a : Fin n → Fin m,
      (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) *
        ∏ j : Fin n, (X (Sum.inl (slot (a j))) : MvPolynomial (Vars ⊕ ι) K) := by
  intro K Vars ι _ _ _ _ m B q x slot D hx step n
  let Z := fun i => (X (Sum.inl (slot i)) : MvPolynomial (Vars ⊕ ι) K)
  have hz (i k : Fin m) : D i (Z k) = 0 := by
    unfold D Z
    rw [Q484.Height.taylorWordX]
    rfl
  have hf (i : Fin m) (l : ℕ) (a : Fin l → Fin m) :
      D i (∏ j : Fin l, Z (a j)) = 0 := by
    suffices ∀ s : Finset (Fin l), D i (∏ j ∈ s, Z (a j)) = 0 from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj, Derivation.leibniz, hz, ih, smul_zero, smul_zero, add_zero]
  have iter (l : ℕ) : step^[l] q =
      ∑ a : Fin l → Fin m, x ^ l * wordDeriv (fun i => D i) a q * ∏ j, Z (a j) := by
    induction l with
    | zero => simp [wordDeriv, Fintype.sum_unique]
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih]
      let e := Fin.snocEquiv (fun _ : Fin (l+1) => Fin m)
      rw [← e.sum_comp (fun a => x ^ (l+1) * wordDeriv (fun i => D i) a q * ∏ j, Z (a j)),
        Fintype.sum_prod_type]
      unfold step
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Derivation.leibniz, hf, Derivation.leibniz, Derivation.leibniz_pow, hx]
      simp only [e, Fin.snocEquiv_apply, wordDeriv_snoc, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, smul_zero, smul_eq_mul, Z, pow_succ]
      ring
  rw [iter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Z, mul_assoc]
