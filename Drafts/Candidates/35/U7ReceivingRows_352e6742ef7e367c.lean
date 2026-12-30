import Q484.ZeroReceive.Level
open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj Classical
open Q484.Geometry Q484.Readout Q484.Mixed Q484.General Q484.Local Q484.Main Q484.Division
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
theorem Q484.ReceivingFull.u7ReceivingRows : (
open CategoryTheory AlgebraicGeometry NormedSpace Q484.Projection.ProjectiveChart Q484.Geometry Q484.Readout Q484.Mixed Q484.General Q484.Local Q484.Main Q484.Division in
open scoped CategoryTheory.MonObj Classical in
∀ {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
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
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (H : ℝ)
    (zero : ep 0 = 0)
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord H (Y + ep (t • v)))
    {W : Type} (σ : W → F →ₐ[K] L),
    ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = ep (((j : L) / (N : L)) • v) ∧
        ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i)) ∧
    ∃ (b : W → Fin n ⊕ T → ZMod N) (bad : W → Finset (FullGrid (Fin n ⊕ T) N)),
      (∀ t (j : ℕ) x, receivingVector E T (σ t) (j • Q + label x) =
        j • z + receivingVector E T (σ t) (label (x + j • b t))) ∧
      (∀ t, (bad t).card * N^2 ≤ (Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad) *
        Nat.card (FullGrid (Fin n ⊕ T) N)) ∧
      ∀ t, ∀ x ∉ bad t, ∀ a : Option (Fin n ⊕ T),
        rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock 0 label x a)).1 ∧
        rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock 0 label (markAddEquiv (b t) x) a)).1 ∧
        rowBound E C.U C.coord H (receivingVector E T (σ t) (gridBlock Q label x a)).1) := by
  intro K Ω L I _ _ _ _ _ _ _ _ _ _ _ A E hM _ _ _ _ _ f _ _ _ p _ _ fw i hn g hdim R₀ hR₀
  obtain ⟨Cbad, grid⟩ := mixed_good_grid_all (Ω := Ω) (p := p) E f fw i hn g hdim R₀ hR₀
  refine ⟨Cbad, ?_⟩
  intro n N inst hdg hp T ft R F expE onto ker Q hQ label hl hi ho ep v w hs
  intro ρ fr base C H zero bound W σ
  obtain ⟨z,hz,hexp,shifts⟩ :=
    receiving_level E hM R F expE onto ker Q hQ label hl hi ho ep v w hp hs
  choose b hbij hshift huniq using fun t => shifts (σ t)
  choose bad hbad rows using fun t =>
    grid hdg hp F (σ t) label expE onto ker hl Q z v ep C.U C.coord H
      zero bound (b t) (fun j => (hexp j).1) (fun j x => (hshift t j x).1)
  exact ⟨z,hz,hexp,b,bad,fun t j x => (hshift t j x).1,hbad,rows⟩
