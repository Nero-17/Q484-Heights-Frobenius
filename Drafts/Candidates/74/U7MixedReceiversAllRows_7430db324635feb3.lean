import Q484.ZeroReceive.Receivers
set_option maxHeartbeats 7200000
set_option maxRecDepth 8192
set_option autoImplicit false
theorem Q484.ReceivingFull.u7MixedReceiversAllRows : (open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain in
open Q484.QuantTheta in
open NormedSpace in
open Q484.Projection.ProjectiveChart in
open CategoryTheory AlgebraicGeometry in
open scoped CategoryTheory.MonObj Classical in
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut in
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase in
open Q484.Local Q484.Smooth MvPolynomial in
open Q484.Mixed Q484.General in
∀ {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (R₀ : E.points) (hR₀ : DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) R₀).toMul)),
    ∃ Cbad : ℕ, ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g) (_ : ¬ p ∣ N)
    {T : Type} [Fintype T]
    (R : E.points × Additive (T → Kˣ)) (F : IntermediateField K Ω)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (w : T → L)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = ep (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * w i))
    {ρ : Type} [Fintype ρ] {dim l : ℕ}
    {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ)
    (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v w u‖ ≤ δ/2)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord H (Y + ep (t • v))),

    ∀ (hw : ∀ i, ‖w i‖ ≤ (p:ℝ)⁻¹/2)
      [NumberField F] [FiniteDimensional K F]
      (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (hpval : ∀ a ∈ place, ‖algebraMap K L (a : K)‖ < 1)
      (mem : ∀ i, Sum.elim v w i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L)))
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
       ‖ev v₀ (P u (markAddEquiv (b v₀.val) x) j)‖ ≤ B) :=
  open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain in
  open Q484.QuantTheta in
  open NormedSpace in
  open Q484.Projection.ProjectiveChart in
  open CategoryTheory AlgebraicGeometry in
  open scoped CategoryTheory.MonObj Classical in
  open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut in
  open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase in
  open Q484.Local Q484.Smooth MvPolynomial in
  open Q484.Mixed Q484.General in
  by
    rename_i K Ω L I fk nk fo co nl cl akl stq ako akc aoc sto A
    intro E hM ao aol stol ul fi f closed al complete p prime norm fw i hn g hdim R₀ hR₀
    obtain ⟨Cbad,grid⟩ := mixed_good_grid_all (Ω:=Ω) (p:=p) E f fw i hn g hdim R₀ hR₀
    refine ⟨Cbad,?_⟩
    intro n N inst hdg hp T ft R F expE onto ker Q hQ label hl hi ho ep v w hs
    intro ρ fr dim l base params good C H δ D ctrl hD τ e ιe zero add hd hd1 hv bound
    intro hw nf fin place maxpl hOver hpval mem incl iso baseEq places Kv embed point
    obtain ⟨σ,lift,isom,compat,hpoint,hρ⟩ :=
      closure_places p F place hpval (Sum.elim v w) mem incl iso baseEq
    refine ⟨σ,lift,isom,compat,hpoint,hρ,?_⟩
    intro U q bits d cut J hq hdeg
    have hq' (t : ↥places) (u : U) m : ‖σ t ((q u).coeff m)‖ ≤ (2:ℝ)^bits := by
      rw [← compat]
      have hnorm (x : Kv t) : ‖lift t x‖ = ‖x‖ := by
        simpa only [map_zero,dist_zero_right] using (isom t).dist_eq x 0
      rw [hnorm]
      exact hq t u m
    intro Y h P a B ev
    obtain ⟨z,hz,hexp,shifts⟩ :=
      receiving_level E hM R F expE onto ker Q hQ label hl hi ho ep v w hp hs
    choose b₀ hbij shear rest using fun t : ↥places => shifts (σ t)
    let b : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N := fun t => if ht : t ∈ places then b₀ ⟨t,ht⟩ else 0
    have he (t : ↥places) : b t.val = b₀ t := dif_pos t.property
    have hshift (t : ↥places) (j : ℕ) (x : Fin n ⊕ T → ZMod N) :
        receivingVector E T (σ t) (j • Q + label x) =
          j • z + receivingVector E T (σ t) (label (x + j • b t.val)) := by
      rw [he]
      exact (shear t j x).1
    choose bad hbad rows using fun t : ↥places =>
      grid hdg hp F (σ t) label expE onto ker hl Q z v ep C.U C.coord H
        zero bound (b t.val) (fun j => (hexp j).1) (hshift t)
    have ht (j : Fin N) : ‖(j.val : L)/N‖ ≤ 1 := by
      have hN : ‖(N : L)‖ = ‖(N : ℚ_[p])‖ := by
        simpa only [map_natCast] using norm_algebraMap' L (N : ℚ_[p])
      have hu : ‖(N : ℚ_[p])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
      rw [norm_div,hN,hu,div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _
    have hiφ (t : ↥places) (x : Kv t) : ‖lift t x‖ = ‖x‖ := by
      simpa [dist_zero_right] using (isom t).dist_eq x 0
    have pn : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hpv (t : ↥places) : ‖(p : Kv t)‖ = (p:ℝ)⁻¹ := by
      rw [← hiφ t, map_natCast]
      rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
    have hu (t : ↥places) (i : T) : ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2 := by
      rw [← hiφ t, show lift t (point t (.inr i)) = Sum.elim v w (.inr i) from congrFun (hpoint t) (.inr i)]
      exact hw i
    have hr : 0 < (p:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans pn)
    have hr1 : (p:ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ pn).le
    have hrad : ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ := by
      have htwo := (Fact.out : p.Prime).two_le
      simpa using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ p-1 by omega)
    refine ⟨?_,z,hz,hexp,b,bad,hshift,hbad,rows,hr,hr1,hrad,hpv,hu,gridRoot_pow label,?_,?_⟩
    · intro u y j hj
      unfold P
      rw [max_eq_left hj]
      exact mixedGridPolynomial_degree e h C D label y cut J (q u) j
    · intro t
      have hs' : ‖(p : Kv t)‖ < 1 := by rw [hpv]; exact inv_lt_one_of_one_lt₀ pn
      letI : NontriviallyNormedField (Kv t) :=
        { (inferInstance : NormedField (Kv t)) with non_trivial := ⟨(p : Kv t)⁻¹, by
            rw [norm_inv, hpv, inv_inv]; exact pn⟩ }
      exact gridTorus_receive label Q z w (fun j => (hexp j).2) (σ t) (b t.val) (hshift t)
        (embed t) (lift t) (isom t) (compat t) (point t) (fun i => congrFun (hpoint t) (.inr i))
        (Fact.out : p.Prime) hp hs' hr hr1 (hrad.trans_eq (hpv t).symm) (hu t)
    · intro t u x hx j hj
      unfold P
      rw [max_eq_left hj]
      exact mixed_places ctrl hD τ (σ t) e h label Q z (b t.val) (Sum.elim v w) zero
        (fun j => (hexp j).1) (hshift t) add hd hd1 hv (embed t) (lift t) (isom t)
        (compat t) (point t) (hpoint t) ht (bad t) (rows t) q bits d cut J (hq' t) hdeg u x hx j hj
