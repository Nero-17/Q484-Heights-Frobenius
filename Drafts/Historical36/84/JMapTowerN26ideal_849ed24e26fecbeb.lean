import Q484.Crystal.TraceDet

namespace Q484.Crystal
open Polynomial
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

def n26DomainAndMarks {R : Type*} [CommRing R] (J : Ideal R) (ι : Type*) : Prop :=
  IsDomain (R ⧸ J) ∧ (J.map (MvPolynomial.C : R →+* MvPolynomial ι R)).IsPrime

theorem n26DomainAndMarks_of_prime {R : Type*} [CommRing R] (J : Ideal R) (ι : Type*)
    (h : J.IsPrime) : n26DomainAndMarks J ι := by
  letI : J.IsPrime := h
  constructor
  · infer_instance
  · have he := MvPolynomial.ker_map (σ := ι) (Ideal.Quotient.mk J)
    rw [Ideal.mk_ker] at he
    rw [← he]
    exact RingHom.ker_isPrime _

theorem n26Ideal {F : Type*} [Field F] (t d : F) (ι : Type*) :
    let J : Ideal (Polynomial (Polynomial (Polynomial (Polynomial F)))) := Ideal.span
      {C (C (C X)) * X - C (C X) * C X - C (C (C (C d))),
       C (C (C X)) + X - C (C (C (C t)))}
    J.IsPrime ∧ J.IsRadical ∧ n26DomainAndMarks (R := Polynomial (Polynomial (Polynomial (Polynomial F)))) J ι := by
  intro J
  let i := algebraMap (Polynomial (Polynomial F)) (FractionRing (Polynomial (Polynomial F)))
  have hi : Function.Injective i := IsFractionRing.injective _ _
  let y := i (C (X * (C t - X) - C d)) / i X
  have hx : i X ≠ 0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hy : i X * y = i (C (X * (C t - X) - C d)) := mul_div_cancel₀ _ hx
  let g := eval₂RingHom i y
  have hker : RingHom.ker g = Ideal.span
      {C X * X - (C (C X) * (C (C (C t)) - C (C X)) - C (C (C d)))} := by
    simpa only [map_sub, map_mul] using surface_trace_det_kernel i hi t d y hy
  let f := eval₂RingHom g (g (C (C (C t)) - C (C X)))
  have hf : RingHom.ker f = J :=
    restoreTraceDet g _ (C (C X)) (C X) X (C (C (C t))) (C (C (C d))) rfl hker
  have hJ : J.IsPrime := by
    rw [← hf]
    exact RingHom.ker_isPrime f
  exact ⟨hJ, hJ.isRadical, n26DomainAndMarks_of_prime (R := Polynomial (Polynomial (Polynomial (Polynomial F)))) J ι hJ⟩

#print axioms n26Ideal
end
end Q484.Crystal
