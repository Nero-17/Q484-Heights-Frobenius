import N1ImageToSJPlane
import N1RawFullInsert
import N1RawWireCollapse
import N1SpecifiedRawSystems
import Q484.Spectral.SJPlaneN7
import N51
import N1RawComplexPlane

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

theorem n1ImageToRawPlaneData : open Q484.Spectral Q484.Tensor Real in
open scoped Classical in
(∀ (raw : ProbeGlobalCost),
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
  Q484.Perimeter.N1RawPlaneData (sjZeroCostN7 raw)) := by
  intro raw collapse move placed wire
  have plane := n1ImageToSJPlane raw collapse move placed wire
  have hr := sjPlaneOrdN7 plane
  obtain ⟨full, insertTrivial⟩ := n1RawFullInsert (sjZeroCostN7 raw) hr
  obtain ⟨pair, singleton⟩ := n1RawWireCollapse (sjZeroCostN7 raw) hr
  have systems := n1SpecifiedRawSystems (sjZeroCostN7 raw) hr
  have iso : ∀ a b, dist (n1RawMap a) (n1RawMap b) = cartesianLength a b := by
    intro a b
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
    simp [n1RawMap, Complex.sub_re, Complex.sub_im, sq]
  exact ⟨iso, full, insertTrivial, pair, singleton, systems,
    n51 n1RawMap iso n1RawPrice (n1RawCost (sjZeroCostN7 raw))
      full insertTrivial pair singleton systems⟩

end
end Q484.Perimeter
