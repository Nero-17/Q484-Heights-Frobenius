import Q484.Readout.ActualLevel
import U3CommonEmbeddingWitness
import U3SameMarkActualGrid
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.U3Common
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}


open Matrix Q484.Quant
variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]

def u3FinalGrid1229 [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {L : IntermediateField K Ω} [NumberField L] {N : ℕ} [NeZero N]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] Tangent E) (exp : Tangent E →+ fieldRows E.total ℂ)
    (t : Tangent E ≃ₗ[ℂ] (Fin n → ℂ)) (u : Tangent E)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L) : Prop :=
    ∃ (hi : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q),
    ∀ k : ℕ,
    ∃ ζ : L, IsPrimitiveRoot ζ N ∧
      towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
    ∀ g : L ≃ₐ[K] L, ∃ κ : (ZMod N)ˣ, g ζ = ζ ^ (κ : ZMod N).val ∧
    (∀ (f : Fin k → (Letter (Fin n) → ZMod N) →ₗ[ZMod N] ZMod N)
        (v : (Fin k → Letter (Fin n)) → ZMod N),
      let a := frequencyPair (fun r => frequencyAction (globalLetter label hi ho Q hf) κ g (f r))
        ((κ ^ (1 - (k : ℤ))) • (globalOrdered label hi ho Q hf k g v))
      orbitEmbedding (towerEmbedding L) g (ζ ^ (frequencyPair f v).val) =
        Complex.exp (2 * Real.pi * Complex.I * a.val / N)) ∧
    ∀ p : Fin k → FullGrid (Fin n) N,
    let q := orderedGridPerm label hi ho Q hf k g p
    let P := gridPointEquiv Q label hi ho
    let σ := embeddingArrow (conjugateEmbedding K L Ω g)
    (∀ r, (q r).1 = (p r).1) ∧
    (∀ r, g • (P (p r)).val.2.1 = (P (q r)).val.2.1) ∧
    (∀ r j, g • (P (p r)).val.2.2 j = (P (q r)).val.2.2 j) ∧
    globalOrdered label hi ho Q hf k g
      (fun z => ∏ r, globalRow (p r).1.val (p r).2.1 (p r).2.2 (z r)) =
      (fun z => ∏ r, globalRow (q r).1.val (q r).2.1 (q r).2.2 (z r)) ∧
    (∀ r, restrictPoints E.total σ (P (p r)).val.2.1 =
      exp (t.symm ((N : ℂ)⁻¹ • (((q r).1.val : ℂ) • t u + periodMatrix e t *ᵥ
        (fun i => (((q r).2.1 i).val : ℂ)))))) ∧
    ∀ r j, restrictPoints E.total σ ((P (p r)).val.2.2 j) =
      exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => (((q r).2.2 j i).val : ℂ)))))

end
end Q484.U3Common
