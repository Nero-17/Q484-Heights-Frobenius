import Q484.MixedFull.DivisionSampleBox
import Q484.MixedFull.RightGrid

open scoped Classical
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem Q484.Mixed.u10CutRightGrid :
  ∀ {F Vars G I Cell : Type} [Field F] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    {d J : ℕ} (hJ : 0 < J) (price : ∀ {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (A err : Matrix X X ℂ)
    (B Z : Matrix I I ℂ) (U V H ε W : ℝ),
    0 ≤ U → 0 ≤ V → 0 ≤ H → 0 ≤ ε → 0 ≤ W →
    inv * (A - err) * basis = B + Z →
    (∀ i x, ‖inv i x‖ ≤ U) →
    (∀ x j, ‖basis x j‖ ≤ V) →
    (∀ x y, ‖A x y‖ ≤ H) →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Z‖ ≤
      (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * U * (H + ε) * V + W)),
    let X := Q484.Smooth.JetIndex d J × G
    ∀ (perm : Equiv.Perm X) (raw : Matrix X X (MvPolynomial Vars F))
      (U lift : Matrix X X F) (x : Vars → F) (τ : F →+* ℂ)
      (inv : Matrix I X ℂ) (basis : Matrix X I ℂ) (err : Matrix X X ℂ)
      (B Z : Matrix I I ℂ) (cell : I → Cell) (R K a : ℕ) (ε W : ℝ),
    let physical := Q484.Mixed.physicalize hJ raw
    let actual := ((Q484.Local.waveShear perm physical).map (MvPolynomial.eval x)).map τ
    let left := ((Q484.Mixed.rightGrid perm physical U lift).map (MvPolynomial.eval x)).map τ
    let corrected := Z + inv * (left - actual) * basis
    inv * basis = 1 →
    inv * (actual - err) * basis = B + Z →
    (∀ i j, cell i ≠ cell j → B i j = 0) →
    Z.rank * R^31 ≤ K * Fintype.card X →
    (lift.rank + (1-U).rank) * R^31 ≤ a * Fintype.card X →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε →
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W →
    inv * basis = 1 ∧
    inv * (left - err) * basis = B + corrected ∧
    (∀ i j, cell i ≠ cell j → B i j = 0) ∧
    (left - actual).rank ≤ lift.rank + (1-U).rank ∧
    corrected.rank * R^31 ≤ (K+a) * Fintype.card X ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W ∧
    ∀ P T H : ℝ, 0 ≤ P → 0 ≤ T → 0 ≤ H →
      (∀ i y, ‖inv i y‖ ≤ P) → (∀ y j, ‖basis y j‖ ≤ T) →
      (∀ y z, ‖left y z‖ ≤ H) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) corrected‖ ≤
        (Fintype.card I : ℝ) * ((Fintype.card X : ℝ)^2 * P * (H + ε) * T + W) := by
  intro F Vars G I Cell _ _ _ _ _ d J hJ price X perm raw U lift x τ
  intro inv basis err B Z cell R K a ε W physical actual left corrected
  intro hinv cut diag hz hbudget small bound
  have loss : (left - actual).rank ≤ lift.rank + (1-U).rank := by
    have node := Q484.Mixed.rightGrid_node (RingHom.id F) x perm physical U lift
    have eq (M : Matrix X X (MvPolynomial Vars F)) :
        M.map (MvPolynomial.map (RingHom.id F)) = M := by
      ext i j m
      simp only [Matrix.map_apply, MvPolynomial.coeff_map, RingHom.id_apply]
    rw [eq, eq] at node
    have trans (D E : Matrix X X F) : (D.map τ - E.map τ).rank ≤ (D-E).rank := by
      have he : D.map τ - E.map τ = (D-E).map τ := by ext i j; simp
      rw [he]
      exact Q484.Local.wave_rank_scalar τ _
    exact (trans _ _).trans node
  have eq : inv * (left - err) * basis = B + corrected := by
    rw [show left - err = (actual - err) + (left - actual) by abel,
      Matrix.mul_add, Matrix.add_mul, cut, add_assoc]
  refine ⟨hinv, eq, diag, loss, ?_, small, bound, ?_⟩
  · have hterm : (inv * (left - actual) * basis).rank ≤ lift.rank + (1-U).rank :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans loss)
    have hr : corrected.rank ≤ Z.rank + (lift.rank + (1-U).rank) :=
      (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add_left hterm _)
    refine (Nat.mul_le_mul_right (R^31) hr).trans ?_
    rw [Nat.add_mul, Nat.add_mul K a]
    exact Nat.add_le_add hz hbudget
  · intro P T H hp ht hh hi hb ha
    exact price inv basis left err B corrected P T H ε W hp ht hh
      ((norm_nonneg _).trans small) ((norm_nonneg _).trans bound)
      eq hi hb ha small bound
