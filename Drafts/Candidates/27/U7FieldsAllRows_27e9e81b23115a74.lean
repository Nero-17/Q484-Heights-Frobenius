import Q484.ZeroReceive.Fields
set_option maxHeartbeats 9000000
set_option maxRecDepth 16384
theorem Q484.ReceivingFull.u7FieldsAllRows : (
(open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain in
open Q484.QuantTheta in
open NormedSpace in
open Q484.Projection.ProjectiveChart in
open CategoryTheory AlgebraicGeometry in
open scoped CategoryTheory.MonObj Classical in
open Q484.Quant Q484.Division Q484.Upper Q484.Scales Q484.Stopping Q484.Criterion in
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut in
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase in
open Q484.Local Q484.Smooth MvPolynomial in
open Q484.Mixed Q484.General in
open Q484.Projection Q484.AddChange Filter Topology in
open Q484.CompareFull in
∀ {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (R : E.points) {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d))
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (u : Kˣ) (a : T → Kˣ) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    [Nonempty (Fin d ⊕ T)]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ex : Y →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin d) ℤ ex.ker)
    (co : Y ≃ₗ[ℂ] (Fin d → ℂ))
    {r₀ : ℕ} {D₀ : ℝ} (rows : measureRows (Ω := Ω) (p := p) E R C l hn expA u a logp hl r₀ D₀)
    (good : E.goodParameters C) (chart : chartGood C)
    (he : letI := E.ambientTopology (L := L); ContinuousAt expA 0) (h0 : expA 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), expA (z.1 + z.2) = expA z.1 + expA z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ expA) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ expA) 0)
    (projective : ProjectiveEmbedding A)
    (hR : DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) R).toMul))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {cexp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E cexp)
    [Algebra Ω L] [IsScalarTower K Ω L] [IsScalarTower ℚ K L]
    (finite : A.MilneFiniteFlat) (fw : geometricIntersectionInput K L)
    (g : ℕ) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hdg : d = 2*g),
    letI : IsUltrametricDist L := (local_norm p L).1
    ∃ (m : ℕ) (f : A.variety.left ⟶ space (Veronese.Coord (Fin m)) K),
      IsClosedImmersion f ∧ f ≫ projection (Veronese.Coord (Fin m)) K = A.variety.hom ∧
      Nonempty (f ⁻¹ᵁ U K none) ∧
    ∃ (Z : E.total.left.Opens) (ρ : Type) (_ : Fintype ρ) (X : ρ → Γ(E.total.left,Z)),
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z ∧
      IsAffineOpen Z ∧ (letI := sectionAlgebra (A := E.total) Z; Function.Surjective (MvPolynomial.aeval (R := K) X)) ∧
    Q484.ChartPhysical.SourcePresentation E Z X ∧
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin d → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → expA (x + y) = expA x + expA y) ∧
    ∃ Cbad : ℕ, ∀ W ∈ 𝓝 (0 : Fin d → L), ∀ V ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      AlgebraicIndependent ℚ (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) ∧
      (¬ IntegralMeasure (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r₀ D₀) ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      ∃ (j : ℤ) (hx : pointSupport E.total (j • M.1).toMul ∈ Z),
      jetControl E C chart expA (receivingRegular E Z X hx) H δ ∧
      (∀ i, ‖Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd) i‖ ≤ δ/2) ∧
      (∀ i, ‖(logp (M.2.toMul i)).toAdd‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) none →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E Z X H (Y + expA (t • l M.1))) ∧
      ((fun (n : ℕ) (R : E.points × Additive (T → Kˣ))
          (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (w : T → L)
          (params : E.parameters (Fin n)) (good : chartGood params)
          {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
          (mem : ∀ i, Sum.elim v w i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L))) =>
          let place := markedPlace (IsScalarTower.toAlgHom ℚ K L).toRingHom
          ∀ {N : ℕ} [NeZero N] (_ : ¬ p ∣ N)
          (F : IntermediateField K Ω)
          (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
          (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
          (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
          (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
          (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
            (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
          (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
          {dim l : ℕ}
          {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
          (hD : SectionDirectionsL (E := E) C params good D)
          (τ : F →ₐ[K] ℂ)
          (e : Fin dim ≃ Fin n ⊕ T)
          (ιe : Fin l ≃ Letter (Fin n ⊕ T))

            [NumberField F] [FiniteDimensional K F]
            [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
            (incl : ∀ t, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K L)) →+* receiveField F p place t)
            (iso : ∀ t, Isometry (incl t))
            (baseEq : ∀ t a, incl t (groundMap p (IsScalarTower.toAlgHom ℚ K L) a) =
              algebraMap F (receiveField F p place t) (algebraMap K F a)),
          let places := primesOverFinset place (𝓞 F)
          let Kv := fun t : ↥places => receiveField F p place t
          let embed := fun t => algebraMap F (Kv t)
          let point := fun t i => incl t ⟨Sum.elim v w i,mem i⟩
          ∃ (σ : ↥places → F →ₐ[K] L) (lift : ∀ t, Kv t →+* L),
            (∀ t, Isometry (lift t)) ∧ (∀ t a, lift t (embed t a) = σ t a) ∧
            (∀ t, lift t ∘ point t = Sum.elim v w) ∧ (∀ t z, lift t (incl t z) = z.val) ∧
          ∀ {U : Type} (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
            (bits d cut J : ℕ)
            (hq : ∀ v₀ u m, ‖embed v₀ ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
            (hdeg : ∀ u, (q u).totalDegree ≤ d),
          let Y := FullGrid (Fin n ⊕ T) N
          let h := mixedDirectionIndex e ιe
          let P := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h C D label y cut (max J (∑ i, j i)) (q u) j
          let a := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q u)
            (mixedCoordinates e h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map e)).1))
          let B := (2:ℝ)^bits * (max 1 H)^d / δ^J
          let ev := fun v₀ => (MvPolynomial.eval (point v₀)).comp (MvPolynomial.map (embed v₀))
          (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) ∧
          ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
            (∀ j : ℕ, (j • z).1 = ep (((j : L)/(N:L)) • v) ∧
             ∀ i, ((j • z).2.toMul i : L) = exp (((j:L)/(N:L))* w i)) ∧
          ∃ (b : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N) (except : ↥places → Finset Y),
            (∀ v₀ : ↥places, ∀ (j:ℕ) x, receivingVector E T (σ v₀) (j • Q + label x) =
                 j • z + receivingVector E T (σ v₀) (label (x + j • b v₀.val))) ∧
            (∀ v₀, (except v₀).card * N^2 ≤ (Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) * Nat.card Y) ∧
            (∀ t : ↥places, ∀ x ∉ except t, ∀ a : Option (Fin n ⊕ T),
              rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock 0 label x a)).1 ∧
              rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock 0 label (markAddEquiv (b t.val) x) a)).1 ∧
              rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock Q label x a)).1) ∧
            (0 < (p:ℝ)⁻¹) ∧ (p:ℝ)⁻¹ ≤ 1 ∧ ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ ∧
            (∀ t : ↥places, ‖(p : Kv t)‖ = (p:ℝ)⁻¹) ∧
            (∀ t : ↥places, ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) ∧
            (∀ x i, (gridRoot label x i : F)^N = 1) ∧
            (∀ (t : ↥places) (x : Y) i, embed t (gridTorus label Q x i : F) =
              exp ((((markAddEquiv (b t.val) x).1.val : Kv t) / N) * point t (.inr i)) *
              embed t (gridRoot label (markAddEquiv (b t.val) x) i : F)) ∧
            ∀ (v₀ : ↥places) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
             ‖embed v₀ (a u x j) - ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (1/2:ℝ)^(cut+1) ∧
             ‖ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B
        ) d M expA (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
          C chart (receivingRegular E Z X hx) (mixed_closure_base E C l hn logp hl M)) ∧
      ∃ c₀ : ℕ, 0 < c₀ ∧ SchemeRemond E T M c₀ Ω) →
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain in
open Q484.QuantTheta in
open NormedSpace in
open Q484.Projection.ProjectiveChart in
open CategoryTheory AlgebraicGeometry in
open scoped CategoryTheory.MonObj Classical in
open Q484.Quant Q484.Division Q484.Upper Q484.Scales Q484.Stopping Q484.Criterion in
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut in
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase in
open Q484.Local Q484.Smooth MvPolynomial in
open Q484.Mixed Q484.General in
open Q484.Projection Q484.AddChange Filter Topology in
open Q484.CompareFull in
∀ {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (R : E.points) {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d))
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (u : Kˣ) (a : T → Kˣ) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    [Nonempty (Fin d ⊕ T)]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ex : Y →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin d) ℤ ex.ker)
    (co : Y ≃ₗ[ℂ] (Fin d → ℂ))
    {r₀ : ℕ} {D₀ : ℝ} (rows : measureRows (Ω := Ω) (p := p) E R C l hn expA u a logp hl r₀ D₀)
    (good : E.goodParameters C)
    (he : letI := E.ambientTopology (L := L); ContinuousAt expA 0) (h0 : expA 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), expA (z.1 + z.2) = expA z.1 + expA z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ expA) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ expA) 0)
    (projective : ProjectiveEmbedding A)
    (hR : DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) R).toMul))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {cexp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E cexp)
    [Algebra Ω L] [IsScalarTower K Ω L] [IsScalarTower ℚ K L]
    (hgu : (baseChangeExtension Ω E).universal)
    (hgc : (baseChangeExtension Ω E).goodParameters (changeChart Ω C))
    (finite : A.MilneFiniteFlat) (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (count : powerTorsionSource K L),
    letI : IsUltrametricDist L := (local_norm p L).1
    ∃ (m : ℕ) (f : A.variety.left ⟶ space (Veronese.Coord (Fin m)) K),
      IsClosedImmersion f ∧ f ≫ projection (Veronese.Coord (Fin m)) K = A.variety.hom ∧
      Nonempty (f ⁻¹ᵁ U K none) ∧
    ∃ (Z : E.total.left.Opens) (ρ : Type) (_ : Fintype ρ) (X : ρ → Γ(E.total.left,Z)),
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z ∧
      IsAffineOpen Z ∧ (letI := sectionAlgebra (A := E.total) Z; Function.Surjective (MvPolynomial.aeval (R := K) X)) ∧
    Q484.ChartPhysical.SourcePresentation E Z X ∧
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin d → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → expA (x + y) = expA x + expA y) ∧
    ∃ Cbad : ℕ, ∀ W ∈ 𝓝 (0 : Fin d → L), ∀ V ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      AlgebraicIndependent ℚ (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) ∧
      (¬ IntegralMeasure (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r₀ D₀) ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      ∃ (j : ℤ) (hx : pointSupport E.total (j • M.1).toMul ∈ Z),
      jetControl E C good expA (receivingRegular E Z X hx) H δ ∧
      (∀ i, ‖Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd) i‖ ≤ δ/2) ∧
      (∀ i, ‖(logp (M.2.toMul i)).toAdd‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) none →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E Z X H (Y + expA (t • l M.1))) ∧
      ((fun (n : ℕ) (R : E.points × Additive (T → Kˣ))
          (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (w : T → L)
          (params : E.parameters (Fin n)) (good : chartGood params)
          {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
          (mem : ∀ i, Sum.elim v w i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L))) =>
          let place := markedPlace (IsScalarTower.toAlgHom ℚ K L).toRingHom
          ∀ {N : ℕ} [NeZero N] (_ : ¬ p ∣ N)
          (F : IntermediateField K Ω)
          (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
          (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
          (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
          (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
          (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
            (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
          (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
          {dim l : ℕ}
          {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
          (hD : SectionDirectionsL (E := E) C params good D)
          (τ : F →ₐ[K] ℂ)
          (e : Fin dim ≃ Fin n ⊕ T)
          (ιe : Fin l ≃ Letter (Fin n ⊕ T))

            [NumberField F] [FiniteDimensional K F]
            [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
            (incl : ∀ t, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K L)) →+* receiveField F p place t)
            (iso : ∀ t, Isometry (incl t))
            (baseEq : ∀ t a, incl t (groundMap p (IsScalarTower.toAlgHom ℚ K L) a) =
              algebraMap F (receiveField F p place t) (algebraMap K F a)),
          let places := primesOverFinset place (𝓞 F)
          let Kv := fun t : ↥places => receiveField F p place t
          let embed := fun t => algebraMap F (Kv t)
          let point := fun t i => incl t ⟨Sum.elim v w i,mem i⟩
          ∃ (σ : ↥places → F →ₐ[K] L) (lift : ∀ t, Kv t →+* L),
            (∀ t, Isometry (lift t)) ∧ (∀ t a, lift t (embed t a) = σ t a) ∧
            (∀ t, lift t ∘ point t = Sum.elim v w) ∧ (∀ t z, lift t (incl t z) = z.val) ∧
          ∀ {U : Type} (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
            (bits d cut J : ℕ)
            (hq : ∀ v₀ u m, ‖embed v₀ ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
            (hdeg : ∀ u, (q u).totalDegree ≤ d),
          let Y := FullGrid (Fin n ⊕ T) N
          let h := mixedDirectionIndex e ιe
          let P := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h C D label y cut (max J (∑ i, j i)) (q u) j
          let a := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q u)
            (mixedCoordinates e h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map e)).1))
          let B := (2:ℝ)^bits * (max 1 H)^d / δ^J
          let ev := fun v₀ => (MvPolynomial.eval (point v₀)).comp (MvPolynomial.map (embed v₀))
          (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) ∧
          ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
            (∀ j : ℕ, (j • z).1 = ep (((j : L)/(N:L)) • v) ∧
             ∀ i, ((j • z).2.toMul i : L) = exp (((j:L)/(N:L))* w i)) ∧
          ∃ (b : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N) (except : ↥places → Finset Y),
            (∀ v₀ : ↥places, ∀ (j:ℕ) x, receivingVector E T (σ v₀) (j • Q + label x) =
                 j • z + receivingVector E T (σ v₀) (label (x + j • b v₀.val))) ∧
            (∀ v₀, (except v₀).card * N^2 ≤ (Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) * Nat.card Y) ∧
            (∀ t : ↥places, ∀ x ∉ except t, ∀ a : Option (Fin n ⊕ T),
              rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock 0 label x a)).1 ∧
              rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock 0 label (markAddEquiv (b t.val) x) a)).1 ∧
              rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock Q label x a)).1) ∧
            (0 < (p:ℝ)⁻¹) ∧ (p:ℝ)⁻¹ ≤ 1 ∧ ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ ∧
            (∀ t : ↥places, ‖(p : Kv t)‖ = (p:ℝ)⁻¹) ∧
            (∀ t : ↥places, ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) ∧
            (∀ x i, (gridRoot label x i : F)^N = 1) ∧
            (∀ (t : ↥places) (x : Y) i, embed t (gridTorus label Q x i : F) =
              exp ((((markAddEquiv (b t.val) x).1.val : Kv t) / N) * point t (.inr i)) *
              embed t (gridRoot label (markAddEquiv (b t.val) x) i : F)) ∧
            ∀ (v₀ : ↥places) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
             ‖embed v₀ (a u x j) - ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B * (1/2:ℝ)^(cut+1) ∧
             ‖ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B
        ) d M expA (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
          C good (receivingRegular E Z X hx) (mixed_closure_base E C l hn logp hl M)) ∧
      ∃ c₀ : ℕ, 0 < c₀ ∧ SchemeRemond E T M c₀ Ω
) := by
  intro presented
  intro K L T _ _ _ _ _ _ A E
  intro Ω _ _ _ _ _ _ _ _ R p hp _ _ _ _
  intro d C l hn expA u a logp hl _ Y _ _ ex basis co
  intro r₀ D₀ rows good he h0 ha hder han projective hR cor dense cexp hexp
  intro _ _ _ hgu hgc finite hclass count
  have dim := Q484.Division.parameter_dimension Ω E hclass hgu C good hgc
  exact presented (Ω := Ω) (p := p) (r₀ := r₀) (D₀ := D₀)
    E R C l hn expA u a logp hl ex basis co rows good good he h0 ha hder han
    projective hR cor dense hexp finite
    (Q484.Local.geometricCounts (Q484.Local.closedTorsion_of_power count)) _ rfl dim
