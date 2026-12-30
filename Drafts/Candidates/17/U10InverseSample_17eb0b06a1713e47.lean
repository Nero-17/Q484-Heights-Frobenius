import Q484.MixedFull.DivisionInverse
import Q484.MixedFull.SignedSample
import Q484.MixedFull.CharacterFrequency
import Q484.Smooth.SimplexSample
import Q484.Smooth.SimplexInterpolationNorm

open Q484.Mixed Q484.Smooth Q484.Arch Q484.FourierCut Q484.ChartPhysical
open scoped Classical

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Mixed.u10InverseSample :
    ∀ {N d k : ℕ} [NeZero N] (J : ℕ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
        (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (B : ℝ),
        (∀ t, V t * M t = 1) → 1 ≤ B →
        (∀ t i j, ‖M t i j‖ ≤ B) → (∀ t i j, ‖V t i j‖ ≤ B) →
        let G := Multiplicative (Fin d → ZMod N)
        let H := Real.log (1 + (d : ℝ) * (B * ((N : ℝ) + (N : ℝ) * J)))
        0 ≤ Q484.Smooth.simplexLoss d J B ∧ 0 ≤ Real.exp (J * H) ∧
        ∃ (χ : G → G →* ℂˣ) (q : G → Fin d → ZMod N) (hq : Function.Bijective q),
          Function.Injective χ ∧
          (∀ a x, (χ a x : ℂ) = ZMod.stdAddChar (dotProduct (q a) (g.val.mulVec x.toAdd))) ∧
          let e := Equiv.prodCongr (Equiv.refl (Q484.Smooth.JetIndex d J)) (Q484.Mixed.frequencyEquiv q hq).symm
          ∀ t : Fin k,
            let basis := Q484.ChartPhysical.signedColumns J
              (fun x : G => Q484.FourierCut.gridPoint (Q484.Mixed.residuePoint (g.val.mulVec x.toAdd)))
              (Q484.FourierCut.symbolDirections (M t))
              (Q484.Arch.frequency (N := N) (fun i : Q484.Smooth.JetIndex d J => i.val))
            let inv := (Q484.Smooth.simplexSampleD (RingHom.id ℂ) χ J (V t) q).submatrix e id
            basis = (Q484.Smooth.simplexSampleU (RingHom.id ℂ) χ J (M t) q).submatrix id e ∧
            inv * basis = 1 ∧ basis * inv = 1 ∧
            (∀ x i, ‖basis x i‖ ≤ Real.exp (J * H)) ∧
            (∀ i x, ‖inv i x‖ ≤ Q484.Smooth.simplexLoss d J B) ∧
            ∀ A : Matrix (Q484.Smooth.JetIndex d J × (Fin d → Fin N)) (Q484.Smooth.JetIndex d J × G) ℂ,
              A * basis = 1 → A = inv ∧ ∀ i x, ‖A i x‖ ≤ Q484.Smooth.simplexLoss d J B
    := by
  intro N d k _ J g M V B hVM hB hM hV G H
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hsize : 1 ≤ 1 + (d : ℝ) * (B * ((N : ℝ) + (N : ℝ) * J)) :=
    le_add_of_nonneg_right (by positivity)
  have hH : 0 ≤ H := Real.log_nonneg hsize
  have hr : 1 + (d : ℝ) * (B * ((N : ℝ) + (N : ℝ) * J)) ≤ Real.exp H :=
    (Real.exp_log (zero_lt_one.trans_le hsize)).symm.le
  refine ⟨by unfold simplexLoss; positivity, (Real.exp_pos _).le, ?_⟩
  let ζ := ZMod.stdAddChar (1 : ZMod N)
  have hz : ζ ^ N = 1 := by
    rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / N) from
      divisionRoot_exp (N := N) (RingHom.id ℂ) ζ rfl]
    exact (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
  obtain ⟨χ,hinj,_,hval⟩ := divisionCharacter d (RingHom.id ℂ) ζ rfl hz
  obtain ⟨κ,_,hs⟩ := divisionFrequencies (α := Unit) (β := Unit)
    (RingHom.id ℂ) ζ rfl hz χ hval (RingHom.id ℂ) g
  let q := globalFrequencies κ (g⁻¹).val (divisionQ (α := Unit) (β := Unit) (d := d)) ((),())
  have hq : Function.Bijective q := (hs ((),())).1
  refine ⟨χ, q, hq, hinj, (hs ((),())).2.2, ?_⟩
  intro e t basis inv
  let U := simplexSampleU (RingHom.id ℂ) χ J (M t) q
  let W := simplexSampleD (RingHom.id ℂ) χ J (V t) q
  have basisEq : basis = U.submatrix id e :=
    signedSample J χ q hq (fun x => g.val.mulVec x.toAdd) (hs ((),())).2.2 (M t)
  obtain ⟨du,ud,ub,db,_⟩ := simplexSamplePair (RingHom.id ℂ) χ J
    (M t) (V t) q hinj (hVM t) hB (hM t) (hV t) hH hr
  have left : inv * basis = 1 := by
    rw [basisEq]
    change W.submatrix e (Equiv.refl _) * U.submatrix (Equiv.refl _) e = 1
    rw [Matrix.submatrix_mul_equiv]
    have pair : W * U = 1 := du
    exact (congrArg (fun A => A.submatrix e e) pair).trans (Matrix.submatrix_one_equiv e)
  have right : basis * inv = 1 := by
    rw [basisEq]
    change U.submatrix id e * W.submatrix e id = 1
    have pair : U * W = 1 := ud
    rw [Matrix.submatrix_mul_equiv, pair]
    rfl
  have loss : ∀ i x, ‖inv i x‖ ≤ simplexLoss d J B := fun i x => db (e i) x
  refine ⟨basisEq, left, right, ?_, loss, ?_⟩
  · intro x i
    rw [basisEq]
    exact ub x (e i)
  · intro A hA
    have unique : A = inv := by
      calc
        A = A * (basis * inv) := by rw [right, Matrix.mul_one]
        _ = inv := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    exact ⟨unique, unique.symm ▸ loss⟩
