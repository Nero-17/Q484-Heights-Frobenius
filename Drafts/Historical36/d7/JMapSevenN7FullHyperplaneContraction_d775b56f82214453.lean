import JMapSevenN7FullChartFlat
import JMapSevenN7ChartTensorKernel

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem n7PrincipalContract {R S : Type} [CommRing R] [CommRing S]
    (α : R →+* S) (inj : Function.Injective α) (t z : R)
    (unit : IsUnit (α t))
    (den : ∀ y : S, ∃ (n : ℕ) (b : R), α b = α t ^ n * y) :
    JPGeoSatIdeal t (Ideal.span (Set.range fun _ : Unit => z)) =
      Ideal.comap α (Ideal.span {α z}) := by
  rw [Set.range_const]
  apply Ideal.ext
  intro x
  rw [Ideal.mem_comap,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨n,hn⟩
    apply (unit.pow n).dvd_mul_left.mp
    rw [← map_pow,← map_mul]
    exact map_dvd α (Ideal.mem_span_singleton.mp hn)
  · rintro ⟨y,hy⟩
    obtain ⟨n,b,hb⟩ := den y
    refine ⟨n,Ideal.mem_span_singleton.mpr ⟨b,inj ?_⟩⟩
    rw [map_mul,map_pow,hy,map_mul,hb,mul_left_comm]

private theorem n7PolyDenom {O F I : Type} [CommRing O] [Field F]
    (u : O →+* F) (π : O)
    (coeff : ∀ x : F, ∃ (n : ℕ) (b : O), u b = u π ^ n * x)
    (q : MvPolynomial I F) :
    ∃ (n : ℕ) (b : MvPolynomial I O), MvPolynomial.map u b =
      MvPolynomial.C (u π) ^ n * q := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨n,b,hb⟩ := coeff x
    exact ⟨n,MvPolynomial.C b,by rw [MvPolynomial.map_C,hb,map_mul,map_pow]⟩
  | add p q hp hq =>
    obtain ⟨n,b,hb⟩ := hp
    obtain ⟨m,c,hc⟩ := hq
    refine ⟨n+m,MvPolynomial.C π ^ m * b + MvPolynomial.C π ^ n * c,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,MvPolynomial.map_C,hb,hc,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,b,hb⟩ := hp
    exact ⟨n,b * MvPolynomial.X i,by rw [map_mul,MvPolynomial.map_X,hb,mul_assoc]⟩

private theorem n7FullContractAux {O F I L S : Type} [CommRing O] [Field F]
    [NontriviallyNormedField L] [CommRing S] [Algebra F S]
    (u : O →+* F) (v : F →+* L) (π : O) (hn : u π ≠ 0)
    (coeff : ∀ x : F, ∃ (n : ℕ) (b : O), u b = u π ^ n * x)
    (T : Set (I → L)) (d : I → S) (i : I)
    (ker : RingHom.ker (MvPolynomial.aeval (R := F) d) = n7FullChartKernel v T)
    (onto : Function.Surjective (MvPolynomial.aeval (R := F) d)) :
    let C := n7FullChartKernel (v.comp u) T
    let R := MvPolynomial I O ⧸ C
    let z := fun k => Ideal.Quotient.mk C (MvPolynomial.X k)
    let E := MvPolynomial.aeval (R := F) d
    ∃ α : R →+* S, Function.Injective α ∧
      (∀ q, α (Ideal.Quotient.mk C q) = E (MvPolynomial.map u q)) ∧
      (∀ k, α (z k) = d k) ∧
      JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range fun _ : Unit => z i)) =
        Ideal.comap α (Ideal.span {d i}) := by
  intro C R z E
  let up := MvPolynomial.map (σ := I) u
  have eq (q : MvPolynomial I O) : q ∈ C ↔ E (up q) = 0 := by
    change q ∈ C ↔ up q ∈ RingHom.ker (MvPolynomial.aeval (R := F) d)
    rw [ker]
    unfold C n7FullChartKernel
    simp only [Ideal.mem_iInf,RingHom.mem_ker]
    refine forall_congr' fun w => ?_
    exact (congrArg (fun a : L => a = 0)
      (MvPolynomial.eval₂Hom_map_hom u w.val v q).symm).to_iff
  let α : R →+* S := Ideal.Quotient.lift C (E.toRingHom.comp up) (fun q h => (eq q).mp h)
  have mk (q : MvPolynomial I O) : α (Ideal.Quotient.mk C q) = E (up q) := rfl
  have inj : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((eq q).mpr hx)
  have coor (k : I) : α (z k) = d k := by
    unfold z
    rw [mk]
    unfold up E
    rw [MvPolynomial.map_X,MvPolynomial.aeval_X]
  have scalar : α (algebraMap O R π) = E (MvPolynomial.C (u π)) := by
    change α (Ideal.Quotient.mk C (MvPolynomial.C π)) = _
    rw [mk]
    exact congrArg E (MvPolynomial.map_C u π)
  refine ⟨α,inj,mk,coor,?_⟩
  rw [← coor i]
  apply n7PrincipalContract α inj
  · rw [scalar]
    exact ((isUnit_iff_ne_zero.mpr hn).map (MvPolynomial.C (σ := I))).map E
  · intro y
    obtain ⟨q,hq⟩ := onto y
    obtain ⟨n,b,hb⟩ := n7PolyDenom u π coeff q
    refine ⟨n,Ideal.Quotient.mk C b,?_⟩
    rw [mk,scalar]
    change E (MvPolynomial.map u b) = _
    rw [hb,map_mul,map_pow]
    exact congrArg (fun a => E (MvPolynomial.C (u π)) ^ n * a) hq

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

private theorem n7ClearFieldCoeff (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] (π : n7_integer_ring M) (hirr : Irreducible π) :
    let O := n7_integer_ring M
    let u := algebraMap O M
    ∀ x : M, ∃ (n : ℕ) (b : O), u b = u π ^ n * x := by
  intro O u x
  letI : IsDiscreteValuationRing O := n7_integer_dvr M
  by_cases hx : ‖x‖ ≤ 1
  · exact ⟨0,⟨x,hx⟩,by rw [pow_zero,one_mul]; rfl⟩
  have nx : x ≠ 0 := by intro e; apply hx; simp [e]
  have small : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
  let b : O := ⟨x⁻¹,small⟩
  have hb : u b = x⁻¹ := rfl
  have nb : b ≠ 0 := fun h => inv_ne_zero nx (hb.symm.trans (by rw [h,map_zero]))
  obtain ⟨n,w,hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible nb hirr
  refine ⟨n,w.val,?_⟩
  rw [← map_pow,← hw,map_mul,hb,mul_comm (x⁻¹),mul_assoc,inv_mul_cancel₀ nx,mul_one]

theorem n7FullHyperplaneContraction {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := {v : I → L | ∃ (Q : A.pointsOver L) (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel coeffMap T
    let R := MvPolynomial I O ⧸ C
    let z := fun k => Ideal.Quotient.mk C (MvPolynomial.X k)
    let V := f ⁻¹ᵁ U K j
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let S := M ⊗[K] Γ(A.variety.left,V)
    let d' := fun k => (1 : M) ⊗ₜ[K] d k
    let E := MvPolynomial.aeval (R := M) d'
    let H := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range fun _ : Unit => z i))
    Module.Flat O R ∧ Module.Flat O (R ⧸ H) ∧
      ∃ α : R →+* S, Function.Injective α ∧
        (∀ q, α (Ideal.Quotient.mk C q) = E (MvPolynomial.map (algebraMap O M) q)) ∧
        (∀ k, α (z k) = d' k) ∧ H = Ideal.comap α (Ideal.span {d' i}) := by
  intro O coeffMap T C R z V d S d' E H
  have flat := n7FullChartFlat M π hirr A f hproj j i
  refine ⟨flat.1,flat.2.1,?_⟩
  have scalar : coeffMap = (algebraMap M L).comp (algebraMap O M) :=
    RingHom.ext (fun _ => rfl)
  have hn : algebraMap O M π ≠ 0 := fun h => hirr.ne_zero (Subtype.ext h)
  have ker := (n7ChartTensorKernel M L A f hproj j).1
  have onto := (n7ChartTensorGenerators M A f hproj j).2.2
  have result := n7FullContractAux (O := ↥O) (F := ↥M) (S := S)
    (algebraMap O M) (algebraMap M L) π hn (n7ClearFieldCoeff M π hirr)
    T d' i ker onto
  rw [← scalar] at result
  exact result

#print axioms n7FullHyperplaneContraction
end
end Q484.PackSeven
