import U11SchemeGlobalReadout

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Readout

theorem schemeMarkedGlobalReadout :
∀ {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
(A E : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [GrpObj E] [IsCommMonObj E] (π : E ⟶ A) [IsMonHom π]
    {KernelSpace TangentSpace ComplexPoints : Type*} {Idx : Type} [Fintype Idx] [DecidableEq Idx] [AddCommGroup KernelSpace] [Module ℚ KernelSpace] [AddCommGroup TangentSpace] [Module ℂ TangentSpace]
    [AddCommGroup ComplexPoints] (i : KernelSpace →+ fieldRows E Ω) (inj : Function.Injective i)
    (exactAt : ∀ x, mapFieldPoints (L := Ω) π x = 0 → ∃ a, i a = x)
    (N threshold : ℕ) [NeZero N]
    (R : schemePoints E (Over.mk (𝟙 (Spec (.of K))))) (Q₀ : fieldRows E L)
    (hQ₀ : N • towerPoints K L Ω E Q₀ = restrictPoints E (fieldPointArrow K Ω) R)
    (cover : ∀ b : fieldRows E Ω, N • b = 0 → ∃ a, towerPoints K L Ω E a = b)
    (k : fieldRows E Ω →+ ComplexPoints) (kinj : Function.Injective k)
    (algebraic : ∀ c : ComplexPoints, N • c = 0 → ∃ b, k b = c)
    (e : (Idx → ℂ) ≃ₗ[ℂ] TangentSpace) (exp : TangentSpace →+ ComplexPoints) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ j, ∃ a : ℤ, z j = a)
    (orbit : ∀ ℓ : ℕ, ℓ.Prime → threshold ≤ ℓ → ℓ ∣ N →
      ∀ q : fieldRows A Ω, ℓ • q = mapFieldPoints π (restrictPoints E (fieldPointArrow K Ω) R) →
      ∀ t : fieldRows A Ω, ℓ • t = 0 →
        ∃ g : Ω ≃ₐ[K] Ω, (∀ y : fieldRows A Ω, N • y = 0 → g • y = y) ∧ g • q = q + t),
  ∀ (u : TangentSpace), exp u = k (restrictPoints E (fieldPointArrow K Ω) R) →
  ∃ Q : fieldRows E L,
    N • (Q - Q₀) = 0 ∧
    N • towerPoints K L Ω E Q = restrictPoints E (fieldPointArrow K Ω) R ∧
    k (towerPoints K L Ω E Q) = exp ((N : ℂ)⁻¹ • u) ∧
    (∀ Q' : fieldRows E L, k (towerPoints K L Ω E Q') = exp ((N : ℂ)⁻¹ • u) → Q' = Q) ∧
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
    (∀ (x : ℕ) (w : Idx → ZMod N) (S : Idx → Idx → ZMod N),
      (∑ a : Fin n → Letter Idx, (d a : ZMod ℓ) *
        galOrdered hd label hinj honto Q hfix n τ
          (fun u => ∏ j, residueRow hd x w S (u j)) a) =
      ∑ a : Fin n → Letter Idx, (d a : ZMod ℓ) *
        ∏ j, residueRow hd x (w + x • v) S (a j)) ∧
    ∀ (x : ℕ) (w : Idx → ZMod N) (S : Idx → Idx → ZMod N),
      ZMod.castHom hd (ZMod ℓ)
        (∑ a : Fin n → Letter Idx, (d a : ZMod N) *
          globalOrdered label hinj honto Q hfix n τ
            (fun u => ∏ j, globalRow x w S (u j)) a) =
      ∑ a : Fin n → Letter Idx, (d a : ZMod ℓ) *
        ∏ j, residueRow hd x (w + x • v) S (a j) := by
  intro K L Ω _ _ _ _ _ _ _ _ A E _ _ _ _ π _ KernelSpace TangentSpace ComplexPoints Idx
    _ _ _ _ _ _ _ i inj exactAt N threshold _ R Q₀ hQ₀ cover k kinj algebraic e exp onto ker orbit u hu
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have ht : N • exp ((N : ℂ)⁻¹ • u) = k (restrictPoints E (fieldPointArrow K Ω) R) := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hn, hu]
  have hd : N • (exp ((N : ℂ)⁻¹ • u) - k (towerPoints K L Ω E Q₀)) = 0 := by
    rw [smul_sub, ht, ← map_nsmul, hQ₀, sub_self]
  obtain ⟨b, hb⟩ := algebraic _ hd
  have hb0 : N • b = 0 := kinj (by rw [map_nsmul, hb, hd, map_zero])
  obtain ⟨a, ha⟩ := cover b hb0
  have ha0 : N • a = 0 := towerPoints_injective K L Ω E (by rw [map_nsmul, ha, hb0, map_zero])
  have hQ : N • towerPoints K L Ω E (a + Q₀) = restrictPoints E (fieldPointArrow K Ω) R := by
    rw [map_add, smul_add, ha, hb0, zero_add, hQ₀]
  have image : k (towerPoints K L Ω E (a + Q₀)) = exp ((N : ℂ)⁻¹ • u) := by
    rw [map_add, ha, map_add, hb, sub_add_cancel]
  refine ⟨a + Q₀, by rw [add_sub_cancel_right, ha0], hQ, image, ?_, ?_⟩
  · intro q hq
    exact towerPoints_injective K L Ω E (kinj (hq.trans image.symm))
  · exact schemeGlobalDetReadout A E π i inj exactAt N threshold R (a + Q₀) hQ cover k kinj algebraic e exp onto ker orbit

end Q484.Readout
