import U11SchemeOrderedRows
import Q484.Readout.Functional

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Readout

theorem schemeOrderedDetReadout :
∀ {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
(A E : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [GrpObj E] [IsCommMonObj E] (π : E ⟶ A) [IsMonHom π]
    {KernelSpace TangentSpace ComplexPoints : Type*} {Idx : Type} [Fintype Idx] [DecidableEq Idx] [AddCommGroup KernelSpace] [Module ℚ KernelSpace] [AddCommGroup TangentSpace] [Module ℂ TangentSpace]
    [AddCommGroup ComplexPoints] (i : KernelSpace →+ fieldRows E Ω) (inj : Function.Injective i)
    (exactAt : ∀ x, mapFieldPoints (L := Ω) π x = 0 → ∃ a, i a = x)
    (N threshold : ℕ) [NeZero N]
    (R : schemePoints E (Over.mk (𝟙 (Spec (.of K))))) (Q : fieldRows E L)
    (hQ : N • towerPoints K L Ω E Q = restrictPoints E (fieldPointArrow K Ω) R)
    (cover : ∀ b : fieldRows E Ω, N • b = 0 → ∃ a, towerPoints K L Ω E a = b)
    (k : fieldRows E Ω →+ ComplexPoints) (kinj : Function.Injective k)
    (algebraic : ∀ c : ComplexPoints, N • c = 0 → ∃ b, k b = c)
    (e : (Idx → ℂ) ≃ₗ[ℂ] TangentSpace) (exp : TangentSpace →+ ComplexPoints) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ j, ∃ a : ℤ, z j = a)
    (orbit : ∀ ℓ : ℕ, ℓ.Prime → threshold ≤ ℓ → ℓ ∣ N →
      ∀ q : fieldRows A Ω, ℓ • q = mapFieldPoints π (restrictPoints E (fieldPointArrow K Ω) R) →
      ∀ t : fieldRows A Ω, ℓ • t = 0 →
        ∃ g : Ω ≃ₐ[K] Ω, (∀ y : fieldRows A Ω, N • y = 0 → g • y = y) ∧ g • q = q + t),
  ∀ (f : MvPolynomial Idx ℚ) (r : ℕ), f.totalDegree ≤ r →
  let n := Fintype.card Idx * r
  ∃ c : (Fin n → Letter Idx) → ℚ, ∃ D : ℕ, ∃ d : (Fin n → Letter Idx) → ℤ,
  0 < D ∧ (∀ a, (d a : ℚ) = (D : ℚ) * c a) ∧
  (∀ (F : Type) [Field F] [CharZero F] (t : F) (U : Matrix Idx Idx F) (z : Idx → F),
    rationalFunctional F c (pureCoordinates n (periodVector t U z)) =
      U.det ^ r * MvPolynomial.aeval z f) ∧
  ∃ hfix : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q,
  ∃ label : (Idx → ZMod N) →+ fieldRows E L,
  ∃ hinj : Function.Injective label,
  ∃ honto : ∀ t : fieldRows E L, N • t = 0 → ∃ v, label v = t,
  (∀ v, k (towerPoints K L Ω E (label v)) = periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], threshold ≤ ℓ → ∀ (hd : ℓ ∣ N) (b : Idx → ℤ),
  ∃ τ : L ≃ₐ[K] L, ∃ v : Idx → ZMod N,
    (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = (fun i => (b i : ZMod ℓ)) ∧
    (∀ (x : ℕ) (w : Idx → ZMod N) (S : Idx → Idx → ZMod N),
      τ • (x • Q + label w) = x • Q + label (w + x • v) ∧
      (∀ j, τ • label (S j) = label (S j)) ∧
      residueRow hd x (w + x • v) S = coordinateShear (fun i => (b i : ZMod ℓ)) (residueRow hd x w S)) ∧
    (∀ (m : ℕ) (z : (Fin m → Letter Idx) → ZMod ℓ),
      galOrdered hd label hinj honto Q hfix m τ z =
        ((intTensorShear m b).map (Int.castRingHom (ZMod ℓ))).mulVec z) ∧
    (∀ (m : ℕ) (x : Fin m → ℕ) (w : Fin m → Idx → ZMod N) (S : Fin m → Idx → Idx → ZMod N),
      ((intTensorShear m b).map (Int.castRingHom (ZMod ℓ))).mulVec
        (fun a => ∏ j, residueRow hd (x j) (w j) (S j) (a j)) =
        (fun a => ∏ j, residueRow hd (x j) (w j + x j • v) (S j) (a j))) ∧
    ∀ (x : ℕ) (w : Idx → ZMod N) (S : Idx → Idx → ZMod N),
      (∑ a : Fin n → Letter Idx, (d a : ZMod ℓ) *
        galOrdered hd label hinj honto Q hfix n τ
          (fun u => ∏ j, residueRow hd x w S (u j)) a) =
      ∑ a : Fin n → Letter Idx, (d a : ZMod ℓ) *
        ∏ j, residueRow hd x (w + x • v) S (a j) := by
  intro K L Ω _ _ _ _ _ _ _ _ A E _ _ _ _ π _ KernelSpace TangentSpace ComplexPoints Idx
    _ _ _ _ _ _ _ i inj exactAt N threshold _ R Q hQ cover k kinj algebraic e exp onto ker orbit
    f r hr n
  obtain ⟨c, hc⟩ := exists_rational_functional f r hr
  let D : ℕ := ∏ a : Fin n → Letter Idx, (c a).den
  have hD : 0 < D := Finset.prod_pos fun a _ => Nat.pos_of_ne_zero (c a).den_ne_zero
  have clear : ∀ a : Fin n → Letter Idx, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * c a := by
    intro a
    have hdvd : (c a).den ∣ D :=
      Finset.dvd_prod_of_mem (fun u => (c u).den) (Finset.mem_univ a)
    obtain ⟨m, hm⟩ := hdvd
    have num : ((c a).den : ℚ) * c a = ((c a).num : ℚ) := by
      rw [mul_comm]
      exact (eq_div_iff (by exact_mod_cast (c a).den_ne_zero : ((c a).den : ℚ) ≠ 0)).mp
        (Rat.num_div_den (c a)).symm
    refine ⟨(m : ℤ) * (c a).num, ?_⟩
    rw [hm, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← num]
    ring
  choose d hdclear using clear
  obtain ⟨hfix, label, hinj, honto, period, shears⟩ :=
    schemeOrderedRowProducts A E π i inj exactAt N threshold R Q hQ cover k kinj algebraic e exp onto ker orbit
  refine ⟨c, D, d, hD, hdclear, hc, hfix, label, hinj, honto, period, ?_⟩
  intro ℓ _ large hd b
  obtain ⟨τ, v, red, action, ordered, rows⟩ := shears ℓ large hd b
  refine ⟨τ, v, red, action, ordered, rows, ?_⟩
  intro x w S
  have eq := (ordered n _).trans (rows n (fun _ => x) (fun _ => w) (fun _ => S))
  exact Finset.sum_congr rfl fun a _ => congrArg (fun y => (d a : ZMod ℓ) * y) (congrFun eq a)

end Q484.Readout
