import Mathlib

open MvPolynomial in
theorem Q484.HeightGrid.ft15PaidMaskedDescent :
∀ {V U X Y S F : Type} [Field F] {K L : V → Type}
  [∀ v, NormedField (K v)] [∀ v, NormedField (L v)] {d J : ℕ}
  (σ : ∀ v, F →+* K v) (τ : ∀ v, K v →+* L v)
  (hτ : ∀ v b, ‖τ v b‖ = ‖b‖) (x : ∀ v, S → K v)
  (pull : Y → X) (ok : X → Prop) (keep : V → X → Prop)
  (except : V → U → Finset (Multiplicative Y))
  (P recv : ℝ) (a : U → Y → (Fin d → ℕ) → F)
  (poly : U → Y → (Fin d → ℕ) → MvPolynomial S F)
  (aligned : V → Equiv.Perm Y → Prop)
  (good : ∀ v u y, y ∉ except v u → keep v (pull y.toAdd) ∧ ok (pull y.toAdd))
  (paid : ∀ v, ∃ sh : Equiv.Perm Y, aligned v sh ∧ ∀ u y,
    keep v (pull y) → ok (pull y) → ∀ j, (∑ t, j t) ≤ J →
    ‖(τ v).comp (σ v) (a u y j) - eval (τ v ∘ x v)
      (MvPolynomial.map ((τ v).comp (σ v)) (poly u (sh y) j))‖ ≤ (2:ℝ)^(-40*P) ∧
    ‖(τ v).comp (σ v) (a u y j)‖ ≤ (2:ℝ)^recv),
  ∃ shift : V → Equiv.Perm (Multiplicative Y),
    (∀ v, ∃ sh : Equiv.Perm Y, aligned v sh ∧ ∀ y, shift v y = Multiplicative.ofAdd (sh y.toAdd)) ∧
    (∀ v u y, y ∉ except v u → ok (pull y.toAdd)) ∧
    ∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
      ‖σ v (a u y.toAdd j) - eval (x v)
        (MvPolynomial.map (σ v) (poly u (shift v y).toAdd j))‖ ≤ (2:ℝ)^(-40*P) ∧
      ‖σ v (a u y.toAdd j)‖ ≤ (2:ℝ)^recv := by
  classical
  intro V U X Y S F _ K L _ _ d J σ τ hτ x pull ok keep except P recv a poly aligned good paid
  choose sh ha bound using paid
  let shift : V → Equiv.Perm (Multiplicative Y) := fun v =>
    ⟨fun y => Multiplicative.ofAdd (sh v y.toAdd),
      fun y => Multiplicative.ofAdd ((sh v).symm y.toAdd),
      fun y => by simp, fun y => by simp⟩
  refine ⟨shift, fun v => ⟨sh v, ha v, fun _ => rfl⟩,
    fun v u y hy => (good v u y hy).2, ?_⟩
  intro v u y hy j hj
  obtain ⟨hk, ho⟩ := good v u y hy
  have h := bound v u y.toAdd hk ho j hj
  have heval (f : MvPolynomial S F) :
      τ v (eval (x v) (MvPolynomial.map (σ v) f)) =
        eval (τ v ∘ x v) (MvPolynomial.map ((τ v).comp (σ v)) f) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, eval₂_comp_left]
  constructor
  · rw [← hτ v, map_sub, heval]
    exact h.1
  · rw [← hτ v]
    exact h.2
