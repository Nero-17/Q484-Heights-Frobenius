import EarlyN5BasisDefect48
import EarlyN5StationBudget48

namespace Q484.Compression

theorem earlyN5FullBasisStation49 {I X V L : Type} [Fintype I] [Fintype X] [DecidableEq X]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : I ≃ X) (basis : Module.Basis X ℂ V) (s k : ℕ)
    (P Q : Fin s → L → Module.End ℂ V) (C D : Fin s → Module.End ℂ V)
    (A B : Fin s → L → Matrix I I ℂ)
    (left : ∀ j l x y, basis.repr (P j l (basis (e y))) (e x) = A j l x y)
    (right : ∀ j l x y, basis.repr (Q j l (basis (e y))) (e x) = B j l x y)
    (terms : Fin s → List (ℂ × List L)) (R : ℝ) (hR : 1 ≤ R)
    (correction : Fin s → ℝ)
    (hc : ∀ j, (Module.finrank ℂ (LinearMap.range (C j - D j)) : ℝ) ≤
      correction j * (Fintype.card X : ℝ))
    (hl : ∀ j l, ((A j l - B j l).rank : ℝ) ≤ (1 / R^18) * (Fintype.card I : ℝ))
    (hn : ∀ j, ((terms j).length : ℝ) ≤ 3 * R)
    (hw : ∀ j, ∀ t ∈ terms j, t.2.length ≤ k * (3 * 2^k)) :
    ∀ j, (((Q484.Compression.station (fun l => LinearMap.toMatrix basis basis (P j l)) (terms j) +
      LinearMap.toMatrix basis basis (C j)) -
      (Q484.Compression.station (fun l => LinearMap.toMatrix basis basis (Q j l)) (terms j) +
      LinearMap.toMatrix basis basis (D j))).rank : ℝ) ≤
      (correction j + 3 * R * ((k * (3 * 2^k) : ℕ) * (1 / R^18 : ℝ))) *
        (Fintype.card X : ℝ) := by
  refine earlyN5StationBudget48 s k
    (fun j l => LinearMap.toMatrix basis basis (P j l))
    (fun j l => LinearMap.toMatrix basis basis (Q j l))
    (fun j => LinearMap.toMatrix basis basis (C j))
    (fun j => LinearMap.toMatrix basis basis (D j))
    terms R hR correction (fun _ _ => 1 / R^18) ?_ ?_ hn hw (fun _ _ => le_rfl)
  · intro j
    rw [← map_sub, Matrix.rank_eq_finrank_range_toLin _ basis basis, Matrix.toLin_toMatrix]
    exact hc j
  · intro j l
    have he := (Q484.Unnumbered20.earlyN5BasisDefect48 e basis (⊤ : Submodule ℂ V)
      (A j l) (B j l) (P j l) (Q j l)
      (((P j l).comp (⊤ : Submodule ℂ V).subtype).codRestrict ⊤ (fun _ => Submodule.mem_top))
      (((Q j l).comp (⊤ : Submodule ℂ V).subtype).codRestrict ⊤ (fun _ => Submodule.mem_top))
      (left j l) (right j l) (fun _ => rfl) (fun _ => rfl)).1
    rw [← map_sub, he, Matrix.rank_reindex, ← Fintype.card_congr e]
    exact hl j l

end Q484.Compression
