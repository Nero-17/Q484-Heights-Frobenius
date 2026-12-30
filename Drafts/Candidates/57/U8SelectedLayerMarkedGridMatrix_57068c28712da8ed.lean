import U8SameFieldMarkedGridSelection
import Q484.Mixed.SelectedMarkedGrid
import Q484.Scales.Paper
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset NormedSpace Q484.Stopping MvPolynomial Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Mixed
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem u8SelectedLayerMarkedGridMatrix : (open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset NormedSpace Q484.Stopping MvPolynomial Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Mixed in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {n : ℕ} {K Ω L T : Type} [Field K] [NumberField K] [Field Ω] [NontriviallyNormedField L]
    [CharZero L] [Algebra K Ω] [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [CharZero Ω] [IsAlgClosed Ω]  [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    (R : E.points × Additive (T → Kˣ))
    (expE : ((Fin n) → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (expA : ((Fin n) → L) → E.ambientPoints L) (v : (Fin n) → L) (w : T → L)
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    [CompleteSpace L] [IsUltrametricDist L] [IsAlgClosed L]
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = expA (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * w i))
    (c : E.parameters (Fin n))
    (l : E.points →+ ((Fin n) → L)) (hl : E.normalizedLog p c l)
    (logG : Kˣ →* Multiplicative L) (hlogG : NormalizedLog p (algebraMap K L) logG)
    (hv : l R.1 = v) (hw : (fun i => (logG (R.2.toMul i)).toAdd) = w)
    (P : MvPolynomial ((Fin n) ⊕ T) ℚ)
    (hz : aeval (Sum.elim (l R.1) (fun i => (logG (R.2.toMul i)).toAdd)) P = 0)
    (hnorm : ‖(p : L)‖ = (p : ℝ)⁻¹)
    [Nonempty ((Fin n) ⊕ T)]  [DecidableEq T]
    {k windowB d : ℕ} {τ : ℂ} {matrix₀ : Matrix ((Fin n) ⊕ T) ((Fin n) ⊕ T) ℂ} {y u : (Fin n) ⊕ T → ℂ}
    {j q : ℕ → ℕ} {δ : ℝ}
    (sel : ∀ᶠ r in atTop, SelectedAt k τ matrix₀ y p windowB d r (j r) (q r))
    (data : BoundedWitness (L := Ω) E T (Fin n) R expE u k p windowB d τ matrix₀ y j q δ)
    {I ρ : Type} [Fintype I] [Fintype ρ]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (he : f ≫ projection I K = A.variety.hom) (i : I)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hn : Nonempty (f ⁻¹ᵁ U K i))
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hggk : GGKComparison (K := K) A)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hn' : 0 < n) (hk : 0 < k) (hwindow : 0 < windowB)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (height Crec : ℕ) (B : ℝ),
    let fieldPower := n^2+n+1+Fintype.card T+1
    ∃ (Cinc e₀ : ℕ) (H₀ G : ℝ), 0 ≤ H₀ ∧ 0 ≤ G ∧
    let H := fun r => stageSystem k τ matrix₀ y d (level windowB d) (cutoff windowB) r (j r)
    let pool := fun r => primeWindowSet (window windowB r (j r))
    ∃ W : Finset ℕ, (∀ a ∈ W, Nat.Prime a) ∧ ∃ F : ℕ → IntermediateField K Ω,
    ∃ (_nf : ∀ r, NumberField (F r)) (_fin : ∀ r, FiniteDimensional K (F r)),
    ∀ᶠ r in atTop,
    let D := F r
    letI : NumberField D := _nf r
    letI : FiniteDimensional K D := _fin r
    let N := (sampledIndex (H r) (pool r) (q r)) ^ k
    let e := Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + Fintype.card T
    Module.finrank K D ≤ N ^ e ∧ unramifiedOutside K D (W ∪ N.primeFactors) ∧
    (Module.finrank ℚ D : ℝ) + Q484.Division.rootDiscr D ≤ divisionBoundConstant K W * (N : ℝ) ^ (e + 1) ∧
    0 < N ∧ ¬ p ∣ N ∧ ∃ Q : vectorPoints E T D, N • Q = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω Q) = complexProductExp expE ((N : ℂ)⁻¹ • u) ∧
    ∃ label : ((Fin n) ⊕ T → ZMod N) →+ vectorPoints E T D,
    (∀ a, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label a)) = periodValue (complexProductExp expE) N a) ∧
    Function.Injective label ∧ (∀ t, N • t = 0 → ∃ a, label a = t) ∧
    Module.finrank ℚ D ≤ N ^ fieldPower ∧
    let m := sampledIndex (H r) (pool r) (q r)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    let s := ⌈smoothR m^31⌉₊^2
    let M := markedSampleCount n g fieldPower ε
    (n+1)*(2*Crec)*q₁ ≤ N^2 ∧
    ∀ [NeZero N] (pureLabel : (Fin n → ZMod N) →+ fieldRows E.total D)
      (_ : ∀ a, (label a).1 = pureLabel (fun i => a (.inl i)))
      (_ : Function.Injective pureLabel)
      (arch : InfinitePlace D → FullGrid (Fin n) N → Prop)
      (har : ∀ w (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N))
      (hh : ∀ w x, arch w x → rowHeight C Q.1 pureLabel x w.embedding ≤ (N:ℝ)^height)
      
      (σ : ↥(primesOverFinset place (𝓞 D)) → (D →ₐ[K] L))
      (hσ : ∀ u a, ‖σ u a‖ = ‖algebraMap D (receiveField D p place u) a‖)
      (accept₁ : ↥(primesOverFinset place (𝓞 D)) → FullGrid (Fin n) N → Prop)
      (rate : ∀ q₁' : ℕ, (n+1)*(2*Crec)*q₁' ≤ N^2 → ∀ u (x : FullGrid (Fin n) N),
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q₁' ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N))
      (ry : ∀ u y, accept₁ u y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ u) (gridBlock 0 pureLabel y j)))
      (rx : ∀ u x, accept₁ u (discShear (0 : Fin n → ZMod N) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ u) (gridBlock Q.1 pureLabel x j))),
      gridSelection (E := E) C Q.1 pureLabel place p g s M e₀ height Cinc H₀ G ∧
      Fintype.card (Option (Fin n))*g ≤ M ∧ M ≤ 2*M ∧ 0 < q₁ ∧
      3 * ((((receivingPlaces D place).card + Fintype.card (InfinitePlace D)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose M) < q₁^M ∧
      (∀ u (x : FullGrid (Fin n) N), (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept₁ u (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (N:ℝ)^height ≤ Real.exp (smoothR m^2)) := by
  intro n K Ω L T fk nk fo fl cl ako akl aol skl akc aoc skc co ao ft
  intro A E hM R expE onto ker expA v w p prime normL towerL complete ultra closed
  intro hs c l hl logG hlogG hv hw P hz hnorm ne dt k windowB d τ matrix₀ y u j q δ sel data
  intro I ρ fi fr f fc he i base C hU count hn g hg hdim hggk place hmax hover
  intro hn' hk hwindow ε hε hε' height Crec B fieldPower
  obtain ⟨Cinc,e₀,H₀,G,hH,hG,grid⟩ :=
    u8SameFieldMarkedGridSelection E f he i C hU count R.1 hn g hg hdim hggk
      place p hn' hk hε hε' fieldPower height Crec B
  refine ⟨Cinc,e₀,H₀,G,hH,hG,?_⟩
  intro H pool
  obtain ⟨W,hW,F,nf,fin,facts⟩ :=
    selected_marked_grid E hM R expE onto ker expA v w hs c l hl logG hlogG hv hw
      P hz hnorm sel data
  refine ⟨W,hW,F,nf,fin,?_⟩
  have growth := (selected_scales hwindow sel).1.m_top
  filter_upwards [facts, growth.eventually grid,
    growth.eventually (eventually_ge_atTop (Module.finrank ℚ K)),
    growth.eventually (eventually_ge_atTop ((n+1)*(2*Crec)))] with r hr hg' hK hC
  intro D
  letI : NumberField D := nf r
  letI : FiniteDimensional K D := fin r
  intro N e
  obtain ⟨hd,hu,hdis,hpos,hp,Q,hQ,hval,label,hlab,hi,ho,_⟩ := hr
  have hmn : sampledIndex (H r) (pool r) (q r) ≤ N := Nat.le_self_pow hk.ne' _
  have hF : Module.finrank ℚ D ≤ N ^ fieldPower := by
    have heq : fieldPower = e+1 := by simp only [fieldPower,e,Fintype.card_fin]
    rw [heq, ← Module.finrank_mul_finrank ℚ K D, pow_succ']
    exact Nat.mul_le_mul (hK.trans hmn) hd
  refine ⟨hd,hu,hdis,hpos,hp,Q,hQ,hval,label,hlab,hi,ho,hF,?_⟩
  intro m q₁ s M
  have hqN : q₁ ≤ N := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast hpos
    apply Nat.le_of_lt_succ
    apply Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^ε) |>.mpr
    have aux := Real.rpow_le_rpow_of_exponent_le hN hε'
    rw [Real.rpow_one] at aux
    exact aux.trans_lt (by push_cast; linarith)
  refine ⟨by rw [sq]; exact Nat.mul_le_mul (hC.trans hmn) hqN, ?_⟩
  intro nz pureLabel hpure hip arch har hh σ hσ accept₁ rate ry rx
  have hfirst : N • Q.1 = restrictPoints E.total (fieldPointArrow K D) R.1 :=
    congrArg Prod.fst hQ
  exact hg' D hF Q.1 pureLabel hip hfirst arch har hh σ hσ accept₁ rate ry rx

end Q484.Mixed
