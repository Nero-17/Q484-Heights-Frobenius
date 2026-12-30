import JMapSevenN7FullChartContractionRadius
import JPackSevenGenericFiber

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

/-- Evaluation on the full set of field-valued coordinates separates the
quotient, even when there is no bound on their norms. -/
private theorem fullKernelFlat {O I L : Type} [CommRing O] [IsDedekindDomain O]
    [NontriviallyNormedField L] (c : O →+* L) (hc : Function.Injective c)
    (T : Set (I → L)) :
    Module.Flat O (MvPolynomial I O ⧸ n7FullChartKernel c T) := by
  let C := n7FullChartKernel c T
  let R := MvPolynomial I O ⧸ C
  let eval : T → R →+* L := fun v =>
    Ideal.Quotient.lift C (n7_chart_map c v.val) (fun _ h => by
      unfold C n7FullChartKernel at h
      exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp h v))
  have separate (x : R) (h : ∀ v, eval v x = 0) : x = 0 := by
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    unfold C n7FullChartKernel
    exact Ideal.mem_iInf.mpr fun v => RingHom.mem_ker.mpr (h v)
  have coeff (v : T) (a : O) : eval v (algebraMap O R a) = c a := by
    change n7_chart_map c v.val (MvPolynomial.C a) = c a
    simp [n7_chart_map]
  letI : Module.IsTorsionFree O R := by
    constructor
    intro a ha
    have nz : c a ≠ 0 := fun h => ha.ne_zero (hc (h.trans (map_zero c).symm))
    intro x y hxy
    apply sub_eq_zero.mp
    apply separate
    intro v
    have eq := congrArg (eval v) hxy
    simp only [Algebra.smul_def,map_mul,coeff] at eq
    exact (map_sub (eval v) x y).trans (sub_eq_zero.mpr (mul_left_cancel₀ nz eq))
  change Module.Flat O R
  infer_instance

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7FullChartFlat {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := fun r : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) r),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) r h k}
    let C := fun r => n7FullChartKernel coeffMap (T r)
    let R := fun r => MvPolynomial I O ⧸ C r
    let z := fun r k => Ideal.Quotient.mk (C r) (MvPolynomial.X k)
    let t := algebraMap O (R j) π
    let J := Ideal.span (Set.range (fun _ : Unit => z j i))
    let H := JPGeoSatIdeal t J
    let loc := algebraMap (R j) (Localization.Away t)
    Module.Flat O (R j) ∧ Module.Flat O (R j ⧸ H) ∧
      Ideal.map loc H = Ideal.map loc J ∧ JPGeoSatIdeal t H = H := by
  intro O coeffMap T C R z t J H loc
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  have inj : Function.Injective coeffMap := by
    intro a b h
    exact Subtype.ext (Subtype.ext h)
  have fac : ∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n := by
    intro b hb
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hirr
    exact ⟨u,n,hu⟩
  exact ⟨fullKernelFlat coeffMap inj (T j),n7_hyperplane_model π (z j i) fac⟩

#print axioms n7FullChartFlat
end
end Q484.PackSeven
