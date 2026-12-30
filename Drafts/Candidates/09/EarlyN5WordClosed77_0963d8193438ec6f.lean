import Q484.Smooth.CoordBounds
import Q484.Smooth.KSlice

namespace Q484.Smooth
set_option maxHeartbeats 2000000

theorem earlyN5WordClosed77 (closed : ∀ {F X E S Z : Type} [Fintype F] [DecidableEq F]
          [Fintype X] [DecidableEq X] (f : X ↪ F)
          (station : Bool → S → Matrix F F ℂ)
          (out : Matrix E F ℂ) (input : Matrix F E ℂ) (v : Z → List S)
          (hs : ∀ b t i, i ∉ Set.range f → ∀ j, station b t i (f j) = 0)
          (hi : ∀ i, i ∉ Set.range f → ∀ j, input i j = 0),
          let small := fun b t => (station b t).submatrix f f
          (∀ b t, station b t * coordIn f = coordIn f * small b t) ∧
          (∀ b (l : List S), (l.map (station b)).prod * coordIn f =
            coordIn f * (l.map (small b)).prod) ∧
          ∀ b, sliceK (station b) v out input =
            sliceK (small b) v (out.submatrix id f) (input.submatrix f id))
    {F X L : Type} [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    {s n : ℕ} (f : X ↪ F) (letter : Bool → L → Matrix F F ℂ)
    (w : Fin s → ℕ → List L) (v : Fin s → Bool → ℕ → ℂ)
    (C : Fin s → Bool → Matrix F F ℂ)
    (hl : ∀ b l i, i ∉ Set.range f → ∀ j, letter b l i (f j) = 0)
    (hc : ∀ a z i, i ∉ Set.range f → ∀ j, C a z i (f j) = 0) :
    let big := fun b (l : List L) => (l.map (letter b)).prod
    let small := fun b (l : List L) => (l.map (fun t => (letter b t).submatrix f f)).prod
    let station := fun b (x : Fin s × Bool) =>
      (∑ t ∈ Finset.range (2*n+1), v x.1 x.2 t • big b (w x.1 t)) + C x.1 x.2
    (∀ b l, (big b l).submatrix f f = small b l) ∧
    (∀ b x i, i ∉ Set.range f → ∀ j, station b x i (f j) = 0) ∧
    ∀ b x, (station b x).submatrix f f =
      (∑ t ∈ Finset.range (2*n+1), v x.1 x.2 t • small b (w x.1 t)) +
        (C x.1 x.2).submatrix f f := by
  intro big small station
  have chain : ∀ b l, big b l * coordIn f = coordIn f * small b l :=
    (closed (E := Unit) (Z := Unit) f letter 0 0 (fun _ => []) hl
      (by intros; rfl)).2.1
  have atEntry (b : Bool) (l : List L) (i : F) (j : X) :
      big b l i (f j) = (coordIn f * small b l) i j := by
    rw [← chain, mul_coordIn_apply]
  have crop (b : Bool) (l : List L) : (big b l).submatrix f f = small b l := by
    ext i j : 1
    rw [Matrix.submatrix_apply, atEntry]
    simp [Matrix.mul_apply, coordIn, f.injective.eq_iff]
  refine ⟨crop, ?_, ?_⟩
  · intro b x i hi j
    have hn : ∀ a, i ≠ f a := fun a e => hi ⟨a,e.symm⟩
    have zero (l : List L) : big b l i (f j) = 0 := by
      rw [atEntry]
      simp [Matrix.mul_apply, coordIn, hn]
    simp [station, Matrix.sum_apply, zero, hc x.1 x.2 i hi j]
  · intro b x
    ext i j : 1
    have same (l : List L) : big b l (f i) (f j) = small b l i j :=
      congrArg (fun T : Matrix X X ℂ => T i j) (crop b l)
    simp only [station, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, same]

end Q484.Smooth
