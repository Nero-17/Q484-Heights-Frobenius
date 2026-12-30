import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Expansion
import Q484.Smooth.Normalize
namespace Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2400000

theorem earlyN5ReverseSlice148 {X E Ξ : Type} [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E] {s n : ℕ}
    (r : Fin s → ℕ) (digits : Fin s × Bool → ℤ → List Ξ)
    (letter : Bool → Ξ → Matrix X X ℂ)
    (C : Bool → Fin s × Bool → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (z : Fin s → Bool) (loss : ℕ) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let bits := fun j : Fin s => z j.rev
    let A := fun b (t : Fin s × Bool) => C b t +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits t ((2 : ℤ)^(r t.1) * kernelFreq n a)).map (letter b)).prod
    let path := fun b => (p.map (fun j => A b (j,bits j))).prod
    let station := fun b (t : Fin s × Bool) => A b (t.1.rev,t.2)
    let endpoint := fun b => Matrix.of fun i j => sliceK (station b) word out input (z,i,j)
    (path false - path true).rank ≤
      (p.map (fun j => (C false (j,bits j) - C true (j,bits j)).rank)).sum + loss →
    (∀ b, endpoint b = out * path b * input) ∧
    (endpoint false - endpoint true).rank ≤
      ((word z).map (fun t => (C false (t.1.rev,t.2) - C true (t.1.rev,t.2)).rank)).sum + loss := by
  intro p bits A path station endpoint budget
  have same {Y : Type} (f : Fin s × Bool → Y) :
      (word z).map (fun t => f (t.1.rev,t.2)) = p.map (fun j => f (j,bits j)) := by
    simp only [word, p, List.ofFn_eq_map, List.map_map, Function.comp_def, bits, Fin.rev_rev]
  have he (b : Bool) : endpoint b = out * path b * input := by
    ext i j : 1
    change (out * ((word z).map (fun t => A b (t.1.rev,t.2))).prod * input) i j = _
    exact congrArg (fun l : List (Matrix X X ℂ) => (out * l.prod * input) i j) (same (A b))
  refine ⟨he, ?_⟩
  rw [he false, he true, ← Matrix.sub_mul, ← Matrix.mul_sub,
    same (fun t => (C false t - C true t).rank)]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans budget)
end Q484.Smooth
