import Q484.Spectral.SJPlaneN7
import N1PlacedImageCompat

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical

theorem n1ImageToSJPlane : (∀ (raw : ProbeGlobalCost),
  (∀ (S : Type) [Fintype S] (y : ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    V ≠ 0 → raw S (fun _ => y) D V = 0) →
  (∀ (S : Type) [Fintype S] (x y : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    raw S y D V ≤ raw S x D V +
      ∑ i, cartesianLength (x i) (y i) * (log (Fintype.card (D i)) / log 2)) →
  (∀ (R : Type) [Fintype R] [Nontrivial R] (y : R → ℝ × ℝ),
    Function.Injective y → ∃ (H : OrdinarySystem R) (t : ℝ), 0 ≤ t ∧
  (∀ (J : Type) [Fintype J] (j : J → R), Function.Injective j →
    ∀ (D : J → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      raw J (y ∘ j) D V = t * (log (H.placed j D V) / log 2)) ∧
  (∀ (J : Type) [Fintype J] (j : J → R), Function.Injective j →
    ∀ (I : Type) [Fintype I] (e : I → J), Function.Surjective e →
    ∀ (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      raw I ((y ∘ j) ∘ e) D V =
        raw J (y ∘ j) (incidenceBasis e D) (incidenceTensor e D V))) →
  (∀ y z : ℝ × ℝ, y ≠ z →
    raw Bool (fun b => if b then z else y) (fun _ => ZMod 2)
      (fun u => wireEnd (u false) (u true)) = cartesianLength y z) →
  SJPlaneN7 raw) := by
  intro raw collapse move placed wire
  refine ⟨collapse, move, ?_, wire⟩
  intro R _ _ y hy
  obtain ⟨H, t, ht, insert, group⟩ := placed R y hy
  exact ⟨H, t, ht, n1PlacedImageCompat (probeEuclideanTarget raw) y hy H t ht insert group⟩

end Q484.Spectral
