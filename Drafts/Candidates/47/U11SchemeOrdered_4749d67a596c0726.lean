import Q484.Readout.SchemeGrid
import Q484.Readout.GaloisOrdered
import Q484.Readout.GaloisProducts

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Readout

theorem schemeOrderedShears :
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
        ((intTensorShear m b).map (Int.castRingHom (ZMod ℓ))).mulVec z) := by
  intro K L Ω _ _ _ _ _ _ _ _ A E _ _ _ _ π _ KernelSpace TangentSpace ComplexPoints Idx
    _ _ _ _ _ _ _ i inj exactAt N threshold _ R Q hQ cover k kinj algebraic e exp onto ker orbit
  have h : towerArrow K L Ω ≫ fieldPointArrow K L = fieldPointArrow K Ω := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K L Ω)
  have hL : N • Q = restrictPoints E (fieldPointArrow K L) R := by
    apply towerPoints_injective K L Ω E
    rw [map_nsmul, hQ]
    change Additive.ofMul (fieldPointArrow K Ω ≫ R.toMul) =
      Additive.ofMul (towerArrow K L Ω ≫ fieldPointArrow K L ≫ R.toMul)
    rw [← Category.assoc, h]
  have hfix : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q := by
    intro g
    rw [hL]
    exact smul_extendPoints g R
  obtain ⟨label, period, hinj, honto, rows⟩ :=
    schemeGridShears A E π i inj exactAt N threshold R Q hQ cover k kinj algebraic e exp onto ker orbit
  refine ⟨hfix, label, hinj, honto, period, ?_⟩
  intro ℓ _ large hd b
  obtain ⟨τ, v, action⟩ := rows ℓ large hd (fun j => (b j : ZMod ℓ))
  have fixed : ∀ w, τ • label w = label w := by
    intro w
    simpa only [zero_smul, zero_add, add_zero] using (action 0 w 0).1
  have move : τ • Q - Q = label v := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    simpa only [one_smul, map_zero, add_zero, zero_add] using (action 1 0 0).1
  have red : (fun j => ZMod.castHom hd (ZMod ℓ) (v j)) = fun j => (b j : ZMod ℓ) := by
    funext j
    have eq := (action 1 0 0).2.2
    unfold residueRow at eq
    rw [coordinateShear_apply] at eq
    have hj := congrFun (congrArg Prod.fst (congrArg Prod.snd (blockCoordinates.injective eq))) j
    simpa using hj
  exact ⟨τ, v, red, action, galOrdered_shear hd label hinj honto Q hfix τ v fixed move b red⟩

end Q484.Readout
