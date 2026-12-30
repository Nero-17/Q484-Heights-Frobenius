import Q484.MixedSlots.ThreeGridExpansion
import Q484.PositiveSection.ZeroDeriv

open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 2800000
theorem Q484.ChartPhysical.u10FullTaylorMarkedFactors :
open Q484.ChartPhysical MvPolynomial in
open scoped Classical in
∀ {K F E Vars ι G Place T : Type} [Field K] [Field F] [Field E]
  [Fintype Vars] [Fintype ι] {d : ℕ} (J H : ℕ)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (s : ℕ → Finset T) (R : ℕ → T → MvPolynomial (Vars ⊕ ι) K)
  (slot : ∀ n, T → Fin n → Vars)
  (values : G → ι → F) (π : Place → Equiv.Perm G)
  (L : Place → Type) [∀ v, Field (L v)] (σ : ∀ v, F →+* L v)
  (u : K →+* E) (ρ : ∀ v, E →+* L v) (Γ : Vars → E)
  (z : ∀ v, L v) (dir : ∀ v, Vars → L v),
  (∀ v n, n ≤ H → ∀ t ∈ s n, ∀ i : Fin n,
    ρ v (Γ (slot n t i)) = dir v (slot n t i) * z v) →
  let Q := fun n => ∑ t ∈ s n, R n t *
    ∏ i : Fin n, (X (Sum.inl (slot n t i)) : MvPolynomial (Vars ⊕ ι) K)
  let read := fun v y => eval₂Hom (eval₂Hom ((ρ v).comp u)
    (fun i => σ v (values (π v y) i))) (fun a => ρ v (Γ a))
  let A := fun v y j n => ∑ t ∈ s n,
    read v y (threeGridTaylor W (R n t) j) * ∏ i : Fin n, dir v (slot n t i)
  ∀ v y (j : Fin d → ℕ), (∑ i, j i) ≤ J → ∀ n ≤ H,
    read v y (threeGridTaylor W (Q n) j) = A v y j n * z v ^ n := by
  intro K F E Vars ι G Place T _ _ _ _ _ d J H W s R slot values π L _ σ u ρ Γ z dir hslot
  intro Q read A v y j _ n hn
  let D := zeroWordD (threeGridField W)
  let fac := fun t => ∏ i : Fin n, (X (Sum.inl (slot n t i)) : MvPolynomial (Vars ⊕ ι) K)
  have killed (k : Fin d) (t : T) : D k (fac t) = 0 := by
    suffices ∀ b : Finset (Fin n), D k (∏ i ∈ b,
        (X (Sum.inl (slot n t i)) : MvPolynomial (Vars ⊕ ι) K)) = 0 from this Finset.univ
    intro b
    induction b using Finset.induction_on with
    | empty => simp
    | @insert i b hi ih =>
      rw [Finset.prod_insert hi, Derivation.leibniz, ih]
      have hx : D k (X (Sum.inl (slot n t i))) = 0 := by
        rw [show D = zeroWordD (threeGridField W) from rfl, Q484.Height.taylorWordX]
        rfl
      rw [hx, smul_zero, smul_zero, add_zero]
  have hw {m : ℕ} (a : Fin m → Fin d) (f : T → MvPolynomial (Vars ⊕ ι) K) :
      wordDeriv (fun i => D i) a (∑ t ∈ s n, f t * fac t) =
      ∑ t ∈ s n, wordDeriv (fun i => D i) a (f t) * fac t := by
    induction m generalizing f with
    | zero => simp only [wordDeriv]
    | succ m ih =>
      have step (t : T) : D (a 0) (f t * fac t) = D (a 0) (f t) * fac t := by
        rw [Derivation.leibniz, killed, smul_zero, zero_add, smul_eq_mul, mul_comm]
      simp only [wordDeriv, map_sum, step]
      exact ih (Fin.tail a) (fun t => D (a 0) (f t))
  have hnode : nodeDerivativePolynomial D (Q n) j =
      ∑ t ∈ s n, nodeDerivativePolynomial D (R n t) j * fac t := by
    unfold nodeDerivativePolynomial wordCoefficient
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := s n)]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : wordIndex ⟨∑ i, j i, a⟩ = j
    · simp only [ha, if_true, mul_assoc, ← Finset.mul_sum]
      exact congrArg (fun b => C (((∑ i, j i).factorial : K)⁻¹) * b) (hw a (R n))
    · simp [ha]
  change read v y (threeGridPack (nodeDerivativePolynomial D (Q n) j)) = _
  rw [hnode, map_sum, map_sum]
  unfold A
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_mul, map_mul, mul_assoc]
  have hf : read v y (threeGridPack (fac t)) =
      (∏ i : Fin n, dir v (slot n t i)) * z v ^ n := by
    unfold fac
    rw [map_prod, map_prod]
    have hx (i : Fin n) : read v y (threeGridPack (X (Sum.inl (slot n t i)))) =
        dir v (slot n t i) * z v := by
      simpa only [read, threeGridPack, eval₂Hom_X', Sum.elim_inl] using hslot v n hn t ht i
    simp only [hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hf]
  rfl
