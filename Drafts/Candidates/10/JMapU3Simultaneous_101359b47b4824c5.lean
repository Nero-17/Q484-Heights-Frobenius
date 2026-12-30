import JMapU3TrueComplex
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical NumberField
open Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main
open Matrix Q484.U3Common Q484.Scales Q484.MovingCompare
open NumberField IsDedekindDomain Q484.CompareFull Q484.Criterion

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace Q484.OneEquation

theorem u3Simultaneous {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]
    (univ : (baseChangeExtension Ω E).universal)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
             (baseChangeExtension Ω E).universal → bostPeriods E)
    (flat : A.MilneFiniteFlat) (model : milneGoodModel A)
    (norm : milneNormalization Ω A)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (x : E.points)
    {F : Type} [NontriviallyNormedField F] [CharZero F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [CompleteSpace F]
    {J : Type} [Finite J] (W : J → Set (Fin n → F)) (hW : ∀ j, W j ∈ 𝓝 0)
    (himag : ∃ i : K, i^2 = -1) (σ : K →+* ℂ)
    {Vars : Type} [DecidableEq Vars] {k d : ℕ} (_hk : 2 ≤ k)
    [IsUltrametricDist F] [IsAlgClosed F] [IsScalarTower ℚ K F]
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
    (e : Fin d → K) (f : MvPolynomial Vars K) (a : Vars → K) (Γp : Vars → F)
    (mem : ∀ i, Γp i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K F)))
    (hdet : (matrix.map (MvPolynomial.eval₂Hom (algebraMap K F) Γp)).det = 1)
    (zero : MvPolynomial.eval₂Hom (algebraMap K F) Γp f = 0)
    {M D : ℕ → ℕ} (scale : PaperScale M D) (cGrid : ℝ)
    (hd : 0 < d) (ηWeight : ℝ) (hη : 0 < ηWeight) :
    let φ := algebraMap K F
    let hφ : ‖φ (p:K)‖ = (p:ℝ)⁻¹ := by
      rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F) p,norm_algebraMap',Padic.norm_p]
    let tensor := Q484.General.polynomialH k matrix e f a
    let h₀ := pureCoordinates k e
    ∃ (imag : K) (c₀ A₁ deg : ℕ) (log : E.points →+ (Fin n → F))
      (s : ℕ) (S : Finset ℕ) (per : Q484.U3Common.Family E (s • x) n),
      imag^2 = -1 ∧ σ imag = Complex.I ∧ 0 < c₀ ∧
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
          ∃ reps : Finset (L →ₐ[ℚ] ℂ), ∃ hmem : σ₀ ∈ reps,
            (∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ) ∧
            (∀ ρ ∈ reps, ∀ z : K, ρ (algebraMap K L z) = σ z) ∧
            (∀ v ∈ places, ∀ _i : Vars → Fin size, ∀ ρ ∈ reps, conjEmbedding ρ ∉ reps) ∧
            (∀ v ∈ places, ∀ _i : Vars → Fin size,
              smoothR m ^ (-ηWeight) * (Module.finrank ℚ L : ℝ) ≤ 2 * (reps.card : ℝ)) ∧
            ∃ (Q : ↥reps → fieldRows E.total L)
              (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L),
              (∀ ρ : ↥reps, U10PeriodRow E Ω (s • x) (per σ) N L ρ.val (Q ρ) (a ρ)) ∧
              (∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) ∧
              (∃ ψ : ↥places → L →ₐ[K] F, ∀ ρ τ : ↥reps,
                ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ,
                (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = ρ.val z) ∧
                ∀ (j : ℕ) (Y : fieldRows E.total ℂ),
                  N • Y = j • restrictPoints E.total (fieldPointArrow K ℂ) (s • x) →
                  ∀ (I : Type) (z : I → Ω), (∀ i, z i ^ N = 1) →
                  ∃ P : fieldRows E.total L × (I → L),
                    towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total P.1) = Y ∧
                    (∀ i, (P.2 i : Ω) = z i) ∧
                    (∀ i, ρ.val (P.2 i) = algebraMap Ω ℂ (z i)) ∧
                    (∀ i, τ.val (P.2 i) ^ N = 1) ∧
                    (∀ v i, ψ v (P.2 i) ^ N = 1) ∧
                    (∀ v t, MvPolynomial.eval₂Hom (ψ v).toRingHom Γp
                      (MvPolynomial.map (algebraMap K L) (tensor t)) =
                        ψ v (algebraMap K L (h₀ t))) ∧
                    ∃ u : ↥reps → Fin n → ZMod N, ∀ ξ, P.1 = j • Q ξ + a ξ (u ξ)) ∧
              (∀ ρ τ : ↥reps, ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ,
                (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = ρ.val z) ∧
                ∃ (w : Fin n → ZMod N) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)),
                  a ρ w = Q τ - Q ρ ∧ (∀ u, a ρ (T u) = a τ u) ∧
                  ∀ (j : ℕ) (Y : fieldRows E.total ℂ),
                    N • Y = j • restrictPoints E.total (fieldPointArrow K ℂ) (s • x) →
                    ∀ (I : Type) (z : I → Ω), (∀ i, z i ^ N = 1) →
                    ∃! P : fieldRows E.total L × (I → L),
                      towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total P.1) = Y ∧
                      (∀ i, (P.2 i : Ω) = z i) ∧
                      ∃! v : ↥reps → Fin n → ZMod N,
                        (∀ ξ, P.1 = j • Q ξ + a ξ (v ξ)) ∧
                        v ρ = T (v τ) + j • w ∧ v τ = T.symm (v ρ - j • w)) ∧
              (∀ ρ τ : ↥reps, ∃ (w : Fin n → ZMod N) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)),
                    a ρ w = Q τ - Q ρ ∧ (∀ u, a ρ (T u) = a τ u) ∧
                    ∀ (j : ℕ) (Y : fieldRows E.total Ω),
                      N • Y = j • restrictPoints E.total (fieldPointArrow K Ω) (s • x) →
                      ∀ (I : Type) (z : I → Ω), (∀ i, z i ^ N = 1) →
                      ∃ p : fieldRows E.total L × (I → L),
                        towerPoints K L Ω E.total p.1 = Y ∧ (∀ i, (p.2 i : Ω) = z i) ∧
                        ∃! v : ↥reps → Fin n → ZMod N,
                          (∀ σ, p.1 = j • Q σ + a σ (v σ)) ∧
                          v ρ = T (v τ) + j • w ∧ v τ = T.symm (v ρ - j • w)) ∧
              (∀ (j : Fin N) (v : Fin n → ZMod N) (B : Fin n → Fin n → ZMod N),
                ∃! y : ↥reps → FullGrid (Fin n) N, y ⟨σ₀,hmem⟩ = (j,v,B) ∧
                (∀ ρ : ↥reps, (gridPoint (Q ρ) (a ρ) (y ρ)).val =
                  (gridPoint (Q ⟨σ₀,hmem⟩) (a ⟨σ₀,hmem⟩) (j,v,B)).val) ∧
                (∀ ρ : ↥reps, N • towerPoints K L Ω E.total
                  (gridPoint (Q ρ) (a ρ) (y ρ)).val.2.1 =
                  j.val • restrictPoints E.total (fieldPointArrow K Ω) (s • x)) ∧
                ∀ ρ τ : ↥reps, ∃! w : Fin n → ZMod N, a ρ w = Q τ - Q ρ ∧
        ∃ T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
          (∀ z, a ρ (T z) = a τ z) ∧
          (∀ U : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
            (∀ z, a ρ (U z) = a τ z) → U = T) ∧
          let e := u3ResidueGrid1229 (Fin n) N
          let f := u3LinearChange1229 w T
          y ρ = u3Perm w T (y τ) ∧ y τ = (u3Perm w T).symm (y ρ) ∧
          y ρ = e.symm (f (e (y τ))) ∧ y τ = e.symm (f.symm (e (y ρ)))) ∧
              ∀ ρ τ : ↥reps, ∃! w : Fin n → ZMod N, a ρ w = Q τ - Q ρ ∧
                ∃ T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
                  (∀ v, a ρ (T v) = a τ v) ∧
                  (∀ U : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
                    (∀ v, a ρ (U v) = a τ v) → U = T) ∧
                  (∀ y, (gridPoint (Q τ) (a τ) y).val =
                    (gridPoint (Q ρ) (a ρ) (u3Perm w T y)).val) ∧
                  (∀ y, (gridPoint (Q ρ) (a ρ) y).val =
                    (gridPoint (Q τ) (a τ) ((u3Perm w T).symm y)).val) ∧
                  let e := u3ResidueGrid1229 (Fin n) N
                  let f := u3LinearChange1229 w T
                  (∀ y, (gridPoint (Q τ) (a τ) y).val =
                    (gridPoint (Q ρ) (a ρ) (e.symm (f (e y)))).val) ∧
                  (∀ y, (gridPoint (Q ρ) (a ρ) y).val =
                    (gridPoint (Q τ) (a τ) (e.symm (f.symm (e y)))).val)) ∧
        (m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^cGrid < size ∧
        Function.Injective (fun j : Fin size => (j.val : ℤ)) ∧
          let grid := fun (_ : Ideal (𝓞 L)) (_ : Vars) (j : Fin size) => (j.val : ℤ)
          let tens := fun j => MvPolynomial.map (algebraMap K L) (tensor j)
          let h₁ := fun v (i : Vars → Fin size) j =>
            MvPolynomial.eval (fun a => (grid v a (i a) : L)) (tens j)
          let b := (m:ℝ)^A₁
          1 ≤ b ∧ (∀ Amax : ℝ, (A₁:ℝ) ≤ Amax → b ≤ (m:ℝ)^Amax) ∧
          (∀ j, (tens j).totalDegree ≤ deg) ∧
          (∀ j, (c₀:L)*algebraMap K L (h₀ j) ∈ (integralClosure ℤ L).toSubring) ∧
          (∀ ψ : L →+* ℂ, ∀ j, ‖ψ (algebraMap K L (h₀ j))‖ ≤ b) ∧
          (∀ v ∈ places, ∀ i j, (c₀:L)*h₁ v i j ∈ (integralClosure ℤ L).toSubring) ∧
          (∀ v ∈ places, ∀ i (ψ : L →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b) ∧
          ∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^3 := by
  intro φ hφ tensor h₀
  obtain ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,hs,hw,hback,hS,levels⟩ :=
    u3TrueComplex E Ω univ bost flat model norm c hc x p W hW himag σ
      _hk matrix e f a Γp mem hdet zero scale cGrid hd ηWeight hη
  refine ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,hs,hw,hback,hS,?_⟩
  filter_upwards [levels] with r level
  intro m N size
  obtain ⟨hN,level'⟩ := level
  refine ⟨hN,?_⟩
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel,field,
    rest⟩ := level'
  refine ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel,field,?_⟩
  intro v₀ places
  letI : v₀.IsMaximal := markedPlace_isMaximal φ (Fact.out : p.Prime)
    (by simpa only [map_natCast] using hφ)
  letI : v₀.LiesOver (Ideal.span {(p : ℤ)}) :=
    markedPlace_liesOver φ (Fact.out : p.Prime) (by simpa only [map_natCast] using hφ)
  letI : Algebra K ℂ := σ.toAlgebra
  obtain ⟨actual,receiving,small,marked,sz,inj,grid⟩ := rest
  refine ⟨actual,receiving,small,?_,sz,inj,grid⟩
  obtain ⟨σ₀,hbase,hI,chars,reps,hmem,mem',base,sep,card,Q,label,row,rel,arch,tail⟩ := marked
  refine ⟨σ₀,hbase,hI,chars,reps,hmem,mem',base,sep,card,Q,label,row,rel,?_,arch,tail⟩
  unfold U10TrueTensorAt at actual
  dsimp only at actual
  obtain ⟨ι,_,_,ψ,lift,_,embed,_,_,_,_,eval,_,_,special⟩ := actual
  refine ⟨ψ,?_⟩
  intro ρ τ
  obtain ⟨al,tw,ext,w,T,_,_,desc⟩ := arch ρ τ
  letI : Algebra Ω ℂ := al
  letI : IsScalarTower K Ω ℂ := tw
  refine ⟨al,tw,ext,?_⟩
  intro j Y hy I z hz
  obtain ⟨P,⟨hp,zp,u,⟨hu,_⟩,_⟩,_⟩ := desc j Y hy I z hz
  have root (i : I) : P.2 i ^ N = 1 := by
    apply Subtype.ext
    change (P.2 i : Ω) ^ N = 1
    rw [zp,hz]
  refine ⟨P,hp,zp,?_,?_,?_,?_,u,hu⟩
  · intro i
    rw [← ext,zp]
  · intro i
    rw [← map_pow,root,map_one]
  · intro v i
    rw [← map_pow,root,map_one]
  · intro v t
    exact (eval v (MvPolynomial.map (algebraMap K L) (tensor t))).symm.trans
      ((congrArg (lift v) (special v t)).trans (embed v (algebraMap K L (h₀ t))))

end Q484.OneEquation
