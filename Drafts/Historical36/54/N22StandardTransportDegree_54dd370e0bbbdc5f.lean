import Q484.MixedSlots.ThreeGridHorizontalDegreeN6

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth
variable {F ι : Type*} [Field F] [CharZero F] [Fintype ι]

private theorem n22SlotTransport {I J : Type*} (r : I → J)
    (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (E : Derivation F (MvPolynomial J F) (MvPolynomial J F))
    (h : ∀ i, rename r (D (X i)) = E (X (r i)))
    (P : MvPolynomial I F) (u : F) (H : ℕ) :
    rename r (transportPolynomial D P u H) =
      transportPolynomial E (rename r P) u H := by
  have step (p : MvPolynomial I F) : rename r (D p) = E (rename r p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hd : D (C a) = 0 := D.map_algebraMap a
      have he : E (C a) = 0 := E.map_algebraMap a
      rw [hd, map_zero, rename_C, he]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, rename_X, hp, h]
  have iter (n : ℕ) : rename r (D^[n] P) = E^[n] (rename r P) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]
  simp only [transportPolynomial, map_sum, map_mul, rename_C, iter]

set_option maxHeartbeats 1200000 in
theorem n22StandardTransport_eq_single (A B : Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :
    jetStandardTransport A B f u H =
      jetManyTransport (fun _ : ι => ()) (fun _ => A) (fun _ => B) f u H := by
  let r := jetManySlot (ι := ι) ()
  let D := jetStandardField ι A B
  let E := jetManyField (fun _ : ι => ()) (fun _ => A) (fun _ => B)
  have gen (i : HorizontalCoordinates ι) : rename r (D (X i)) = E (X (r i)) := by
    unfold E
    rw [jetManyField, polynomialField_X]
    rcases i with a | b
    · rfl
    · cases b
      · unfold D
        rw [jetStandardField, polynomialField_X]
        change rename r (1 : MvPolynomial (HorizontalCoordinates ι) F) = 1
        exact map_one _
      · rfl
  have tr := n22SlotTransport r D E gen (rename Sum.inl f) u H
  rw [rename_rename] at tr
  have ev (w : F) :
      (aeval (jetManyVars (ι := ι) (fun _ : Unit => w))).comp (rename r) =
        jetSpecialize (ι := ι) w := by
    ext i
    rw [AlgHom.comp_apply, rename_X, aeval_X, jetSpecialize, aeval_X]
    rcases i with a | b
    · rfl
    · cases b <;> rfl
  unfold jetStandardTransport centralTransport jetManyTransport
  rw [← ev, AlgHom.comp_apply]
  exact congrArg (aeval (jetManyVars (ι := ι)
    (fun _ : Unit => ((A^3-27*B^2).eval 0)⁻¹))) tr

theorem n22StandardTransportDegree (A B : Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :
    (jetStandardTransport A B f u H).totalDegree ≤ f.totalDegree + 2*H := by
  rw [n22StandardTransport_eq_single]
  exact jetManyTransport_exact_degreeN6 (fun _ : ι => ()) (fun _ => A) (fun _ => B) f u H

#print axioms n22StandardTransportDegree
end Q484.CrystalFull
