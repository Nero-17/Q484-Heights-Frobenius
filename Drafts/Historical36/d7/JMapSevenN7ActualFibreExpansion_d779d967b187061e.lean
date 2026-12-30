import JMapSevenN7GraphActualEquiv
import JMapSevenN7GraphQuotientUnits
import JPackSevenGraphGeneration
import JPackSevenGraphExpansion

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192

private theorem n7_map_coeff {K R H : Type} [Field K] [CommRing R] [Algebra K R]
    (x : H → R) (P : MvPolynomial H K)
    {F : Type*} [Field F] [Algebra K F] (φ : R →ₐ[K] F) :
    φ (MvPolynomial.aeval x P) =
      MvPolynomial.eval (fun t => φ (x t)) (MvPolynomial.map (algebraMap K F) P) := by
  have eq : φ.toRingHom.comp (MvPolynomial.aeval (R := K) x).toRingHom =
      (MvPolynomial.eval (fun t => φ (x t))).comp (MvPolynomial.map (algebraMap K F)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [AlgHom.commutes]
    · intro t
      simp
  exact DFunLike.congr_fun eq P

/-- One family of representatives in the actual coordinate ring, chosen
before the coefficient field for the evaluation is specified. -/
private theorem n7_expand_all {K H I : Type} [Field K] [Fintype H] [Fintype I]
    (B : Ideal (MvPolynomial H K))
    (X Z d : I → MvPolynomial H K ⧸ B)
    (i : I)
    (tr : ∀ k, Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z i) *
      Ideal.Quotient.mk (Ideal.span (Set.range d)) (X k) =
      Ideal.Quotient.mk (Ideal.span (Set.range d)) (Z k)) :
    let coords := fun t => Ideal.Quotient.mk B (MvPolynomial.X t)
    let Δ := fun p q => X p * Z q - X q * Z p
    (∀ p q, Δ p q ∈ Ideal.span (Set.range d)) ∧
    ∃ P : I → I → I → MvPolynomial H K,
      (∀ p q, Δ p q = ∑ k, MvPolynomial.aeval coords (P p q k) * d k) ∧
      ∀ (F : Type*) [Field F] [Algebra K F] (φ : (MvPolynomial H K ⧸ B) →ₐ[K] F) (p q : I),
        φ (Δ p q) = ∑ k, MvPolynomial.eval (fun t => φ (coords t))
          (MvPolynomial.map (algebraMap K F) (P p q k)) * φ (d k) := by
  classical
  intro coords Δ
  have mem (p q : I) : Δ p q ∈ Ideal.span (Set.range d) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    unfold Δ
    rw [map_sub,map_mul,map_mul,← tr q,← tr p]
    ring
  choose P hp _ using fun p q => n7_graph_expansion (L := K) coords
    (n7_graph_generation B) d (Δ p q) (mem p q)
  refine ⟨mem,P,hp,?_⟩
  intro F _ _ φ p q
  rw [hp,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,n7_map_coeff]

theorem n7ActualFibreExpansion {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (D : Standard A e ![i,j,r])
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j) :
    let B := RingHom.ker (n7_chart_map (algebraMap K (n7_graph_pairs A e i j r L → L))
      (n7_graph_variables (L := L) A e i j r))
    let R := MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ B
    let coords := fun t => Ideal.Quotient.mk B (MvPolynomial.X t)
    let X := fun k => coords (.inl k)
    let Y := fun k => coords (.inr (.inl k))
    let Z := fun k => coords (.inr (.inr k))
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let y₀ := fun k => ambientEval _ z hz (ratios A e ![i,j,r] 1 k)
    let d := fun k => Y k - algebraMap K R (y₀ k)
    let J := Ideal.span (Set.range d)
    let Q := Ideal.Quotient.mk J
    let Δ := fun p q => X p * Z q - X q * Z p
    y₀ j = 1 ∧ Q (X r) * Q (Z i) = 1 ∧ IsUnit (Q (X r)) ∧ IsUnit (Q (Z i)) ∧
    (∀ k, Q (X r) * Q (Z k) = Q (X k)) ∧
    (∀ k, Q (Z i) * Q (X k) = Q (Z k)) ∧
    (∀ p q, Δ p q ∈ J) ∧
    ∃ P : I → I → I → MvPolynomial (I ⊕ (I ⊕ I)) K,
      (∀ p q, Δ p q = ∑ k, MvPolynomial.aeval coords (P p q k) * d k) ∧
      ∀ (F : Type*) [Field F] [Algebra K F] (φ : R →ₐ[K] F) (p q : I),
        φ (Δ p q) = ∑ k, MvPolynomial.eval (fun t => φ (coords t))
          (MvPolynomial.map (algebraMap K F) (P p q k)) * φ (d k) := by
  intro B R coords X Y Z z y₀ d J Q Δ
  let a : Fin 3 → I := ![i,j,r]
  let v := D.coord (ratios A e a)
  let J' := Ideal.span (Set.range (fun k => v (1,k) - algebraMap K Γ(D.T.left,⊤) (y₀ k)))
  let Q' := Ideal.Quotient.mk J'
  obtain ⟨_,E,hE,image⟩ := n7GraphActualEquiv A e he i j r L D
  have hd : d = fun k => Ideal.Quotient.mk B
      (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.C (y₀ k)) := by
    funext k
    rw [map_sub]
    rfl
  have hj : J' = J.map (E : R →+* Γ(D.T.left,⊤)) := by
    unfold J
    rw [hd]
    exact (image y₀).symm
  let W := Ideal.quotientEquivAlg J J' E hj
  have ex (k) : W (Q (X k)) = Q' (v (0,k)) := by
    change Q' (E (Ideal.Quotient.mk B (MvPolynomial.X (.inl k)))) = _
    rw [hE,MvPolynomial.aeval_X]
    rfl
  have ez (k) : W (Q (Z k)) = Q' (v (2,k)) := by
    change Q' (E (Ideal.Quotient.mk B (MvPolynomial.X (.inr (.inr k))))) = _
    rw [hE,MvPolynomial.aeval_X]
    rfl
  obtain ⟨diag,_,_,one,_,_,left,right⟩ := n7GraphQuotientUnits A e he a D hz
  have unit : Q (X r) * Q (Z i) = 1 := by
    apply W.injective
    rw [map_mul,ex,ez,map_one]
    exact one
  have hleft (k) : Q (X r) * Q (Z k) = Q (X k) := by
    apply W.injective
    rw [map_mul,ex,ez,ex]
    exact left k
  have hright (k) : Q (Z i) * Q (X k) = Q (Z k) := by
    apply W.injective
    rw [map_mul,ez,ex,ez]
    exact right k
  have rev : Q (Z i) * Q (X r) = 1 := (mul_comm _ _).trans unit
  exact ⟨diag,unit,⟨⟨_,_,unit,rev⟩,rfl⟩,⟨⟨_,_,rev,unit⟩,rfl⟩,hleft,hright,
    n7_expand_all B X Z d i hright⟩

#print axioms n7ActualFibreExpansion
end Q484.PackSeven
