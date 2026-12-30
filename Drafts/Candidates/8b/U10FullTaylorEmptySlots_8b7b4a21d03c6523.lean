import Q484.MixedSlots.ThreeGridExpansion
import Q484.HeightComplex.TaylorGenerators
import Q484.Readout.DirectionalJet

open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxHeartbeats 2800000
theorem Q484.ChartPhysical.u10FullTaylorEmptySlots :
open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical in
∀ {K F E Vars ι G Place : Type} [Field K] [Field F] [Field E]
  [Fintype Vars] [Fintype ι] {m d : ℕ}
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (q x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
  (values : G → ι → F) (π : Place → Equiv.Perm G)
  (L : Place → Type) [∀ v, Field (L v)] (σ : ∀ v, F →+* L v)
  (u : K →+* E) (ρ : ∀ v, E →+* L v) (Γ : Vars → E)
  (z : ∀ v, L v) (dir : ∀ v, Vars → L v),
  IsEmpty Vars →
  let D := zeroWordD (threeGridField B)
  let step := fun f : MvPolynomial (Vars ⊕ ι) K =>
    ∑ i : Fin m, x * X (Sum.inl (slot i)) * D i f
  let Q := fun n : ℕ => C ((n.factorial : K)⁻¹) * step^[n] q
  let read := fun v y => eval₂Hom (eval₂Hom ((ρ v).comp u)
    (fun i => σ v (values (π v y) i))) (fun a => ρ v (Γ a))
  let A := fun v y (j : Fin d → ℕ) (n : ℕ) => ∑ a : Fin n → Fin m,
    read v y (threeGridTaylor W
      (C ((n.factorial : K)⁻¹) * x ^ n * wordDeriv (fun i => D i) a q) j) *
      ∏ k : Fin n, dir v (slot (a k))
  m = 0 ∧ (∀ n, Q n = if n = 0 then q else 0) ∧
  (∀ H : ℕ, (∑ n ∈ Finset.range (H+1), Q n) = q) ∧
  ∀ v y (j : Fin d → ℕ) (n : ℕ),
    A v y j n = (if n = 0 then read v y (threeGridTaylor W q j) else 0) ∧
    read v y (threeGridTaylor W (Q n) j) = A v y j n * z v ^ n := by
  intro K F E Vars ι G Place _ _ _ _ _ m d B W q x slot values π L _ σ u ρ Γ z dir h D step Q read A
  have hm : m = 0 := by
    by_contra hn
    exact h.false (slot ⟨0,Nat.pos_of_ne_zero hn⟩)
  have hs (f : MvPolynomial (Vars ⊕ ι) K) : step f = 0 := by
    exact Finset.sum_eq_zero (fun i _ => (h.false (slot i)).elim)
  have hQ (n : ℕ) : Q n = if n = 0 then q else 0 := by
    cases n with
    | zero => simp [Q]
    | succ n => simp [Q, Function.iterate_succ_apply', hs]
  refine ⟨hm,hQ,?_,?_⟩
  · intro H
    simp_rw [hQ]
    simp
  intro v y j n
  cases n with
  | zero =>
    rw [hQ]
    simp [A, Fintype.sum_unique, wordDeriv]
  | succ n =>
    have ha : A v y j (n+1) = 0 := by
      exact Finset.sum_eq_zero (fun a _ => (h.false (slot (a 0))).elim)
    have hw (l : ℕ) (a : Fin l → Fin d) :
        wordDeriv (fun i => zeroWordD (threeGridField W) i) a 0 = 0 := by
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [wordDeriv, map_zero]
        exact ih _
    have ht : threeGridTaylor W 0 j = 0 := by
      simp [threeGridTaylor, nodeDerivativePolynomial, wordCoefficient, hw]
    rw [hQ, ha]
    simp [ht]
