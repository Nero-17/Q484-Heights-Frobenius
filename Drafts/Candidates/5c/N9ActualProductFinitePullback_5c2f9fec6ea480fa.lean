import Mathlib
import Q484.Geometry.AbelianTopology
import JMapSevenN9FWAbelianSpecialization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000

theorem n9ActualProductFinitePullback :
∀ {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k N : ℕ),
    let m := CategoryTheory.Limits.Pi.map (f := fun _ : Fin k => A.variety)
      (g := fun _ : Fin k => A.variety) (fun _ : Fin k => A.multiplication (N : ℤ))
    let B := n9FWActualAbelian A s k
    ∀ (hfin : AlgebraicGeometry.IsFinite m.left),
      (∀ (T : Over (Spec (CommRingCat.of L))) (x : T ⟶ B.variety) (i : Fin k),
        fwTestEquiv A s k T (x ≫ (Over.pullback s).map m) i =
          fwTestEquiv A s k T x i ≫ A.multiplication (N : ℤ)) ∧
      B.multiplication (N : ℤ) = (Over.pullback s).map m ∧
      AlgebraicGeometry.IsFinite (B.multiplication (N : ℤ)).left := by
  intro K L _ _ A s k N m B hfin
  let P := incidencePower (Fin k) A.variety
  have coord (T : Over (Spec (CommRingCat.of L))) (x : T ⟶ B.variety) (i : Fin k) :
      fwTestEquiv A s k T (x ≫ (Over.pullback s).map m) i =
        fwTestEquiv A s k T x i ≫ A.multiplication (N : ℤ) := by
    let π := Pi.π (fun _ : Fin k => A.variety) i
    have hm : m ≫ π = π ≫ A.multiplication (N : ℤ) :=
      Pi.map_π (f := fun _ : Fin k => A.variety) (g := fun _ : Fin k => A.variety) (fun _ : Fin k => A.multiplication (N : ℤ)) i
    change ((Over.mapPullbackAdj s).homEquiv T P).symm (x ≫ (Over.pullback s).map m) ≫ π =
      (((Over.mapPullbackAdj s).homEquiv T P).symm x ≫ π) ≫ A.multiplication (N : ℤ)
    rw [(Over.mapPullbackAdj s).homEquiv_naturality_right_symm x m,
      Category.assoc, hm, Category.assoc]
  have eq : B.multiplication (N : ℤ) = (Over.pullback s).map m := by
    let T := B.variety
    letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
    letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
    let x : T ⟶ B.variety := 𝟙 _
    have powers (n : ℕ) : fwTestEquiv A s k T (x ^ n) = (fwTestEquiv A s k T x) ^ n := by
      have hl := fwTestGroupLaws A s k T
      induction n with
      | zero => rw [pow_zero, pow_zero]; exact hl.2.1
      | succ n ih => rw [pow_succ, pow_succ, hl.2.2.1, ih]
    have test : x ≫ B.multiplication (N : ℤ) = x ≫ (Over.pullback s).map m := by
      apply (fwTestEquiv A s k T).injective
      funext i
      rw [coord]
      have hb : x ≫ B.multiplication (N : ℤ) = x ^ N := by
        simpa only [natCast_zsmul, _root_.toMul_nsmul, _root_.toMul_ofMul] using
          B.multiplication_apply (N : ℤ) (Additive.ofMul x)
      rw [hb, powers]
      change (fwTestEquiv A s k T x i) ^ N = _
      symm
      simpa only [natCast_zsmul, _root_.toMul_nsmul, _root_.toMul_ofMul] using
        A.multiplication_apply (N : ℤ) (Additive.ofMul (fwTestEquiv A s k T x i))
    simpa only [x, Category.id_comp] using test
  refine ⟨coord, eq, ?_⟩
  rw [eq]
  exact MorphismProperty.overPullbackMap (P := @AlgebraicGeometry.IsFinite) s m hfin

end Q484.Local
