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

theorem u3ScaleDivisionLabels1229
    (univ : (baseChangeExtension Ω E).universal)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
             (baseChangeExtension Ω E).universal → bostPeriods E)
    (flat : A.MilneFiniteFlat) (model : milneGoodModel A)
    (norm : milneNormalization Ω A)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (x : E.points)
    {F : Type} [NontriviallyNormedField F] [CharZero F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [CompleteSpace F]
    {J : Type} [Finite J] (W : J → Set (Fin n → F)) (hW : ∀ j, W j ∈ 𝓝 0) :
    ∃ (log : E.points →+ (Fin n → F)) (m : ℕ) (S : Finset ℕ)
      (D : Family E (m • x) n),
      E.normalizedLog p c log ∧ 0 < m ∧ (∀ j, log (m • x) ∈ W j) ∧
      log x = (m : F)⁻¹ • log (m • x) ∧ (∀ q ∈ S, Nat.Prime q) ∧
      ∀ N : ℕ, 0 < N →
      ∃ L : IntermediateField K Ω, ∃ _nf : NumberField L,
        FiniteDimensional K L ∧ IsGalois K L ∧
        Module.finrank K L ≤ N ^ (n ^ 2 + n + 1) ∧
        unramifiedOutside K L (S ∪ N.primeFactors) ∧
        (Module.finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤
          divisionBoundConstant K S * (N : ℝ) ^ (n ^ 2 + n + 1 + 1) ∧
        (∀ z : Ω, z ^ N = 1 → z ∈ L) ∧
        ∀ σ : K →+* ℂ, letI := σ.toAlgebra; ∀ τ : L →ₐ[K] ℂ, ∃ _a : Algebra Ω ℂ, ∃ _h : IsScalarTower K Ω ℂ,
          (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = τ z) ∧
          ∃ (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
            N • towerPoints K L Ω E.total Q =
              restrictPoints E.total (fieldPointArrow K Ω) (m • x) ∧
            towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) =
              (D σ).exp ((N : ℂ)⁻¹ • (D σ).u) ∧
            (∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
              periodValue ((D σ).exp.comp (D σ).e.toLinearMap.toAddMonoidHom) N v) ∧
            Function.Bijective (gridPoint Q label) ∧
            ∀ [NeZero N] (t : Tangent E ≃ₗ[ℂ] (Fin n → ℂ)),
              u3FinalGrid1229 E Ω (L := L) (D σ).e (D σ).exp t (D σ).u Q label := by
  obtain ⟨log,m,S,D,hn,hm,hw,back,hS,levels⟩ :=
    commonEmbeddingWitness E Ω univ bost flat model norm c hc x p W hW
  refine ⟨log,m,S,D,hn,hm,hw,back,hS,?_⟩
  intro N hN
  obtain ⟨L,nf,fin,gal,deg,ram,disc,roots,compat⟩ := levels N hN
  letI : NumberField L := nf
  refine ⟨L,nf,fin,gal,deg,ram,disc,roots,?_⟩
  intro σ
  letI := σ.toAlgebra
  intro τ
  obtain ⟨aΩ,hΩ,ext,Q,label,hdiv,hQ,hl,bij⟩ := compat σ τ
  letI : Algebra Ω ℂ := aΩ
  letI : IsScalarTower K Ω ℂ := hΩ
  refine ⟨aΩ,hΩ,ext,Q,label,hdiv,hQ,hl,bij,?_⟩
  intro inst t
  obtain ⟨hi,ho,hf,_⟩ := Q484.Readout.u3SameMarkActualGrid (K := K) (L := L) (Ω := Ω)
    E (D σ).e (D σ).exp (D σ).integral t (D σ).u Q label x m hm hdiv bij hQ hl
  exact ⟨hi,ho,hf,fun k => Q484.Readout.actual_level_grid E L roots
    (D σ).e (D σ).exp (D σ).integral t (D σ).u Q label hi ho hf hQ hl k⟩

#print axioms u3ScaleDivisionLabels1229
end
end Q484.U3Common
