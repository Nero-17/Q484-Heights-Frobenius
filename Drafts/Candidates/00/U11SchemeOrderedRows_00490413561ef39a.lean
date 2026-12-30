import U11SchemeOrdered
import Q484.Readout.GaloisProducts

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Readout

theorem schemeOrderedRowProducts :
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
    ∀ (m : ℕ) (x : Fin m → ℕ) (w : Fin m → Idx → ZMod N) (S : Fin m → Idx → Idx → ZMod N),
      ((intTensorShear m b).map (Int.castRingHom (ZMod ℓ))).mulVec
        (fun a => ∏ j, residueRow hd (x j) (w j) (S j) (a j)) =
        (fun a => ∏ j, residueRow hd (x j) (w j + x j • v) (S j) (a j)) := by
  intro K L Ω _ _ _ _ _ _ _ _ A E _ _ _ _ π _ KernelSpace TangentSpace ComplexPoints Idx
    _ _ _ _ _ _ _ i inj exactAt N threshold _ R Q hQ cover k kinj algebraic e exp onto ker orbit
  obtain ⟨hfix, label, hinj, honto, period, shears⟩ :=
    schemeOrderedShears A E π i inj exactAt N threshold R Q hQ cover k kinj algebraic e exp onto ker orbit
  refine ⟨hfix, label, hinj, honto, period, ?_⟩
  intro ℓ _ large hd b
  obtain ⟨τ, v, red, action, ordered⟩ := shears ℓ large hd b
  refine ⟨τ, v, red, action, ordered, ?_⟩
  intro m x w S
  obtain ⟨w₁, S₁, hw, hS, prod⟩ :=
    galOrdered_rows hd label hinj honto Q hfix m τ x w S
  have ew : w₁ = fun j => w j + x j • v := by
    funext j
    apply hinj
    exact add_left_cancel ((hw j).symm.trans (action (x j) (w j) (S j)).1)
  have eS : S₁ = S := by
    funext j l
    apply hinj
    exact (hS j l).symm.trans ((action (x j) (w j) (S j)).2.1 l)
  rw [ew, eS] at prod
  exact (ordered m _).symm.trans prod

end Q484.Readout
