import U10SameLevelTrueTensor
import Q484.OneEquation.JetData
import Q484.MixedFull.MarkedCoordinates
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main
open Matrix Q484.U3Common Q484.Scales Q484.MovingCompare
open NumberField IsDedekindDomain Q484.CompareFull Q484.Criterion
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

open Q484.Mixed MvPolynomial
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]
theorem u10MixedJetTrueTensor1229
    (univ : (baseChangeExtension Ω E).universal)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
             (baseChangeExtension Ω E).universal → bostPeriods E)
    (flat : A.MilneFiniteFlat) (model : milneGoodModel A)
    (norm : milneNormalization Ω A)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) {T : Type} [Fintype T] [DecidableEq T] (R : E.points × Additive (T → Kˣ))
    {F : Type} [NontriviallyNormedField F] [CharZero F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [CompleteSpace F]
    {J : Type} [Finite J] (W : J → Set (Fin n → F)) (hW : ∀ j, W j ∈ 𝓝 0)
    (himag : ∃ i : K, i^2 = -1) (σ : K →+* ℂ)
    {k d : ℕ} (hk : 2 ≤ k)
    [IsUltrametricDist F] [IsAlgClosed F] [IsScalarTower ℚ K F]
    [IsScalarTower ℚ ℚ_[p] F]
    (l : E.points →+ (Fin n → F)) (hl : E.normalizedLog p c l)
    (logp : Kˣ →* Multiplicative F) (hg : NormalizedLog p (algebraMap K F) logp)
    (index : Fin d ≃ Letter (Fin n ⊕ T))
    (f₀ : MvPolynomial (Fin n ⊕ T) ℚ) (a : (Fin n ⊕ T) → K)
    (zero : aeval (Sum.elim (l R.1) (fun i => (logp (R.2.toMul i)).toAdd)) f₀ = 0)
    {M D : ℕ → ℕ} (scale : PaperScale M D) (cGrid : ℝ)
    (ηWeight : ℝ) (hη : 0 < ηWeight) :
    let x := R.1
    let Γp := Sum.elim (l R.1) (fun i => (logp (R.2.toMul i)).toAdd)
    let matrix := liftedJet K index
    let e := (algebraMap ℚ K) ∘ jetDirection (Fin n ⊕ T) ℚ ∘ index
    let f := MvPolynomial.map (algebraMap ℚ K) f₀
    let mem := mixed_closure_base E c l hl logp hg R
    (matrix.map (eval₂Hom (algebraMap K F) Γp)).det = 1 ∧
    eval₂Hom (algebraMap K F) Γp f = 0 ∧
    let φ := algebraMap K F
    let hφ : ‖φ (p:K)‖ = (p:ℝ)⁻¹ := by
      rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F) p,norm_algebraMap',Padic.norm_p]
    let tensor := Q484.General.polynomialH k matrix e f a
    let h₀ := pureCoordinates k e
    ∃ (imag : K) (c₀ A₁ deg : ℕ) (log : E.points →+ (Fin n → F))
      (s : ℕ) (S : Finset ℕ) (per : Q484.U3Common.Family E (s • x) n),
      log = l ∧ imag^2 = -1 ∧ σ imag = Complex.I ∧ 0 < c₀ ∧
      E.normalizedLog p c log ∧ 0 < s ∧ (∀ j, log (s • x) ∈ W j) ∧
      log x = (s : F)⁻¹ • log (s • x) ∧ (∀ q ∈ S, Nat.Prime q) ∧
      ∀ᶠ r in atTop,
        let m := M r
        let N := m^k
        let size := ⌊(m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^cGrid⌋₊ + 1
        ∃ hN : 0 < N, letI : NeZero N := ⟨hN.ne'⟩;
        ∃ L : IntermediateField K Ω, ∃ _nf : NumberField L,
        FiniteDimensional K L ∧ IsGalois K L ∧
        Module.finrank K L ≤ N ^ (n ^ 2 + n + 1) ∧
        unramifiedOutside K L (S ∪ N.primeFactors) ∧
        (Module.finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤
          divisionBoundConstant K S * (N : ℝ) ^ (n ^ 2 + n + 1 + 1) ∧
        (∀ z : Ω, z ^ N = 1 → z ∈ L) ∧
        (∀ τ : K →+* ℂ, letI := τ.toAlgebra; Compatible E Ω (s • x) (per τ) N L) ∧
        (∀ (Q P : fieldRows E.total L) (a b : (Fin n → ZMod N) →+ fieldRows E.total L),
          N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) (s • x) →
          N • towerPoints K L Ω E.total P = restrictPoints E.total (fieldPointArrow K Ω) (s • x) →
          Function.Bijective (gridPoint Q a) → Function.Bijective (gridPoint P b) →
          GridRelabel Q P a b) ∧
        (∀ e₁ : ℕ, k*(n^2+n+2)+1 ≤ e₁ →
          (Module.finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤ (M r:ℝ)^e₁) ∧
        let v₀ := markedPlace φ
        letI : v₀.IsMaximal := markedPlace_isMaximal φ (Fact.out : p.Prime)
          (by simpa only [map_natCast] using hφ)
        letI : v₀.LiesOver (Ideal.span {(p:ℤ)}) := markedPlace_liesOver φ (Fact.out : p.Prime)
          (by simpa only [map_natCast] using hφ)
        let places := primesOverFinset v₀ (𝓞 L)
        U10TrueTensorAt p L v₀ Γp mem k matrix e f a ∧
        U10Receiving L p v₀ ∧
        (D r:ℝ)^(-exponent d k) ≤ 1 / (Module.finrank ℚ K : ℝ) ∧
        (∃ σ₀ : L →ₐ[ℚ] ℂ, (∀ t : K, σ₀ (algebraMap K L t) = σ t) ∧
          σ₀ (algebraMap K L imag) = Complex.I ∧
          SameLevelCharacters N k d (Fin ⌈X m^3⌉₊) σ₀.toRingHom ∧
          letI : Algebra K ℂ := σ.toAlgebra
          ∃ reps : Finset (L →ₐ[ℚ] ℂ), σ₀ ∈ reps ∧
            (∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ) ∧
            (∀ ρ ∈ reps, ∀ z : K, ρ (algebraMap K L z) = σ z) ∧
            (∀ v ∈ places, ∀ _i : (Fin n ⊕ T) → Fin size, ∀ ρ ∈ reps, conjEmbedding ρ ∉ reps) ∧
            (∀ v ∈ places, ∀ _i : (Fin n ⊕ T) → Fin size,
              smoothR m ^ (-ηWeight) * (Module.finrank ℚ L : ℝ) ≤ 2 * (reps.card : ℝ)) ∧
            ∃ (Q : ↥reps → fieldRows E.total L)
              (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L),
              (∀ ρ : ↥reps, U10PeriodRow E Ω (s • x) (per σ) N L ρ.val (Q ρ) (a ρ)) ∧
              ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) ∧
        (m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^cGrid < size ∧
        Function.Injective (fun j : Fin size => (j.val : ℤ)) ∧
          let grid := fun (_ : Ideal (𝓞 L)) (_ : (Fin n ⊕ T)) (j : Fin size) => (j.val : ℤ)
          let tens := fun j => MvPolynomial.map (algebraMap K L) (tensor j)
          let h₁ := fun v (i : (Fin n ⊕ T) → Fin size) j =>
            MvPolynomial.eval (fun a => (grid v a (i a) : L)) (tens j)
          let b := (m:ℝ)^A₁
          1 ≤ b ∧ (∀ Amax : ℝ, (A₁:ℝ) ≤ Amax → b ≤ (m:ℝ)^Amax) ∧
          (∀ j, (tens j).totalDegree ≤ deg) ∧
          (∀ j, (c₀:L)*algebraMap K L (h₀ j) ∈ (integralClosure ℤ L).toSubring) ∧
          (∀ ψ : L →+* ℂ, ∀ j, ‖ψ (algebraMap K L (h₀ j))‖ ≤ b) ∧
          (∀ v ∈ places, ∀ i j, (c₀:L)*h₁ v i j ∈ (integralClosure ℤ L).toSubring) ∧
          (∀ v ∈ places, ∀ i (ψ : L →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b) ∧
          ∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^3 := by
  intro x Γp matrix e f mem
  have hdet : (matrix.map (eval₂Hom (algebraMap K F) Γp)).det = 1 := by
    rw [← RingHom.map_det, show matrix.det = 1 from liftedJet_det K index, map_one]
  have hz : eval₂Hom (algebraMap K F) Γp f = 0 := by
    let τ := IsScalarTower.toAlgHom ℚ K F
    have hh : ∀ q : MvPolynomial (Fin n ⊕ T) ℚ,
        eval₂Hom τ.toRingHom Γp (MvPolynomial.map (algebraMap ℚ K) q) = aeval Γp q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp only [map_add,hf,hg]
      | mul_X f i hf => simp only [map_mul,MvPolynomial.map_X,eval₂Hom_X',aeval_X,hf]
    exact (hh f₀).trans zero
  refine ⟨hdet,hz,?_⟩
  have hd : 0 < d := Nat.zero_lt_of_lt (index.symm (.inl ())).isLt
  obtain ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,rest⟩ :=
    u10SameLevelTrueTensor E Ω univ bost flat model norm c hc x p W hW himag σ
      hk matrix e f a Γp mem hdet hz scale cGrid hd ηWeight hη
  have heq : log = l := (E.exists_unique_normalizedLog (L := F) p c hc).unique hn hl
  exact ⟨imag,c₀,A₁,deg,log,s,S,per,heq,hi,hσ,hc₀,hn,rest⟩

end
end Q484.OneEquation
