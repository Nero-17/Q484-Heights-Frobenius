import Q484.Smooth.CoordBounds
import Q484.Smooth.KSlice

namespace Q484.Smooth

theorem earlyN5LeftClosed76 {F X E S Z : Type} [Fintype F] [DecidableEq F]
    [Fintype X] [DecidableEq X] (f : X ↪ F)
    (station : Bool → S → Matrix F F ℂ)
    (out : Matrix E F ℂ) (input : Matrix F E ℂ) (v : Z → List S)
    (hs : ∀ b t j, j ∉ Set.range f → ∀ i, station b t (f i) j = 0)
    (ho : ∀ j, j ∉ Set.range f → ∀ i, out i j = 0) :
    let small := fun b t => (station b t).submatrix f f
    (∀ b t, coordOut f * station b t = small b t * coordOut f) ∧
    (∀ b (l : List S), coordOut f * (l.map (station b)).prod =
      (l.map (small b)).prod * coordOut f) ∧
    ∀ b, sliceK (station b) v out input =
      sliceK (small b) v (out.submatrix id f) (input.submatrix f id) := by
  intro small
  have extend {J : Type} (T : Matrix J F ℂ)
      (hz : ∀ j, j ∉ Set.range f → ∀ i, T i j = 0) :
      T = T.submatrix id f * coordOut f := by
    ext i j : 1
    by_cases h : j ∈ Set.range f
    · obtain ⟨a,rfl⟩ := h
      simp [Matrix.mul_apply, coordOut, f.injective.eq_iff]
    · have hn : ∀ a, j ≠ f a := fun a e => h ⟨a,e.symm⟩
      simp [Matrix.mul_apply, coordOut, hn, hz j h i]
  have step (b : Bool) (t : S) : coordOut f * station b t = small b t * coordOut f := by
    have h := extend (coordOut f * station b t) (by
      intro j hj i
      rw [coordOut_mul_apply]
      exact hs b t j hj i)
    refine h.trans ?_
    congr 1
    ext i j : 1
    exact coordOut_mul_apply f (station b t) i (f j)
  have chain (b : Bool) (l : List S) : coordOut f * (l.map (station b)).prod =
      (l.map (small b)).prod * coordOut f := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mul_assoc, step, Matrix.mul_assoc, ih, Matrix.mul_assoc]
  refine ⟨step, chain, ?_⟩
  intro b
  have hi : coordOut f * input = input.submatrix f id := by
    ext i j : 1
    exact coordOut_mul_apply f input i j
  funext a
  unfold sliceK
  conv_lhs => rw [extend out ho]
  rw [Matrix.mul_assoc (out.submatrix id f) (coordOut f), chain,
    ← Matrix.mul_assoc (out.submatrix id f) _ (coordOut f), Matrix.mul_assoc _ (coordOut f), hi]

end Q484.Smooth
