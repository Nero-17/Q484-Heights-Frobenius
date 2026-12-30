import Mathlib
import Q484.Geometry.Milne
import N9ProductCoordinateUpdate
import N9IncidencePowerFiniteMapQualified
import N9ActualProductFinitePullback
open Q484.Local
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
theorem Q484.Local.n9ActualProductMilneTerminal :
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
∀ {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ)
    (hM : A.MilneFiniteFlat) (hN : 0 < N),
    let m := CategoryTheory.Limits.Pi.map (f := fun _ : Fin k => A.variety)
      (g := fun _ : Fin k => A.variety) (fun _ : Fin k => A.multiplication (N : ℤ))
    let B := n9FWActualAbelian A s k
    (∀ (T : Over (Spec (CommRingCat.of L))) (x : T ⟶ B.variety) (i : Fin k),
      fwTestEquiv A s k T (x ≫ (Over.pullback s).map m) i =
        fwTestEquiv A s k T x i ≫ A.multiplication (N : ℤ)) ∧
    B.multiplication (N : ℤ) = (Over.pullback s).map m ∧
    AlgebraicGeometry.IsFinite (B.multiplication (N : ℤ)).left := by
  intro K L _ _ A s k N hM hN m B
  exact n9ActualProductFinitePullback A s k N (n9IncidencePowerFiniteMap A k N (fun i => (n9ProductCoordinateUpdate A k N (hM N hN).1 i).2)).1
