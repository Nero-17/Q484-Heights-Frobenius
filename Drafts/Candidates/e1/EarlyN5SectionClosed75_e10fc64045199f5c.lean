import Q484.Smooth.CoordBounds
import Q484.Smooth.KSlice

namespace Q484.Smooth

theorem earlyN5SectionClosed75 {F X E S Z : Type} [Fintype F] [DecidableEq F]
    [Fintype X] [DecidableEq X] (f : X ↪ F)
    (station : Bool → S → Matrix F F ℂ)
    (out : Matrix E F ℂ) (input : Matrix F E ℂ) (v : Z → List S)
    (hs : ∀ b t i, i ∉ Set.range f → ∀ j, station b t i (f j) = 0)
    (hi : ∀ i, i ∉ Set.range f → ∀ j, input i j = 0) :
    let small := fun b t => (station b t).submatrix f f
    (∀ b t, station b t * coordIn f = coordIn f * small b t) ∧
    (∀ b (l : List S), (l.map (station b)).prod * coordIn f =
      coordIn f * (l.map (small b)).prod) ∧
    ∀ b, sliceK (station b) v out input =
      sliceK (small b) v (out.submatrix id f) (input.submatrix f id) := by
  intro small
  have extend {J : Type} (T : Matrix F J ℂ)
      (hz : ∀ i, i ∉ Set.range f → ∀ j, T i j = 0) :
      T = coordIn f * T.submatrix f id := by
    ext i j : 1
    by_cases h : i ∈ Set.range f
    · obtain ⟨a,rfl⟩ := h
      simp [Matrix.mul_apply, coordIn, f.injective.eq_iff]
    · have hn : ∀ a, i ≠ f a := fun a e => h ⟨a,e.symm⟩
      simp [Matrix.mul_apply, coordIn, hn, hz i h j]
  have step (b : Bool) (t : S) : station b t * coordIn f = coordIn f * small b t := by
    have h := extend (station b t * coordIn f) (by
      intro i h j
      rw [mul_coordIn_apply]
      exact hs b t i h j)
    refine h.trans ?_
    congr 1
    ext i j : 1
    exact mul_coordIn_apply f (station b t) (f i) j
  have chain (b : Bool) (l : List S) : (l.map (station b)).prod * coordIn f =
      coordIn f * (l.map (small b)).prod := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, step, Matrix.mul_assoc]
  refine ⟨step, chain, ?_⟩
  intro b
  have ho : out * coordIn f = out.submatrix id f := by
    ext i j : 1
    exact mul_coordIn_apply f out i j
  funext a
  unfold sliceK
  conv_lhs => rw [extend input hi]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc out _ (coordIn f), chain,
    ← Matrix.mul_assoc out (coordIn f), ho]

end Q484.Smooth
