import Q484.Projection.SymmetricHeight
import N9ActualProductBaseChangedAvoidance

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry in
open Q484.Projection.ProjectiveChart TopologicalSpace Topology in
open scoped CategoryTheory.MonObj Classical ENat in
open Q484.Local in
theorem Q484.Local.n9SymmetricProductBaseChangedAvoidance :
∀ {L : Type} [Field L] {K : Type} [Field K] [NumberField K] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (hM : A.MilneFiniteFlat)
    (symmetric : Q484.AddChange.SymmetricHeight (K := K)
      (n9FWActualAbelian (L := K) A (𝟙 (Spec (.of K))) k)),
    let B₀ := n9FWActualAbelian (L := K) A (𝟙 (Spec (.of K))) k
    ∃ (n : ℕ) (e₀ : B₀.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e₀ ∧ e₀ ≫ projection (Fin n) K = B₀.variety.hom ∧
      (∃ (h : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F], B₀.pointsOver F → ℝ)
        (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
        (∀ (n : ℕ) y, h F (n • y) = (n : ℝ)^2 * h F y) ∧
        (∀ P : B₀.points, h F (B₀.extend F P) = h K (B₀.extend K P)) ∧
        ∀ (y : B₀.pointsOver F) (a : Fin n)
          (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e₀ ⁻¹ᵁ U K a),
          |Q484.AddChange.affineHeight (Q484.AddChange.pivotRatios e₀ a y hy) - h F y| ≤ C) ∧
    let I := Fin n
    letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    ∃ (g : GradedRingHom (grading I K) (grading I L))
      (h : HomogeneousIdeal.irrelevant (grading I L) ≤ (HomogeneousIdeal.irrelevant (grading I K)).map g)
      (e : (n9FWActualAbelian A s k).variety.left ⟶ space I L),
      IsClosedImmersion e ∧ e ≫ projection I L = (n9FWActualAbelian A s k).variety.hom ∧
      e ≫ Proj.map g h = pullback.fst (incidencePower (Fin k) A.variety).hom s ≫
        (Over.pullbackId.app (incidencePower (Fin k) A.variety)).inv.left ≫ e₀ ∧
      (∀ i : I, Proj.map g h ⁻¹ᵁ U K i = U L i) ∧
      ∀ (W : Set (fwBase A s k)) (hw : IsClosed W) (hi : IsIrreducible W)
    (a : ℕ) (hd : topologicalKrullDim W = a) (N : ℕ) (hN : 0 < N)
    (b : Fin k → (Over.mk s ⟶ A.variety)),
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    let B := n9FWActualAbelian A s k
    let F := (B.multiplication N).left ≫ e
    let y := (fwPointEquiv A s k (CategoryTheory.Limits.Pi.lift b)).left ≫ F
    let good := fun f : grading I L 1 => f.val ≠ 0 ∧
      y (⊥ : PrimeSpectrum L) ∉ Proj.basicOpen (grading I L) f.val
    let cut := fun f : grading I L 1 =>
      F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
    let hit := fun x : Fin k → (Over.mk s ⟶ A.variety) => ∀ i, (x i)^N = (b i)^N
    let V := fun p : List ↥(Q484.Projection.ProjectiveChart.grading I L 1) =>
      p.foldl (fun Y f => Y ∩ cut f) W
    let Pure := fun (Y : Set (fwBase A s k)) (d : ℕ) =>
      topologicalKrullDim Y = d ∧
      ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = d
    ∃ (fs : List (grading I L 1)) (Z : Set (fwBase A s k))
      (S T : Finset (Fin k → (Over.mk s ⟶ A.variety))),
      fs.length ≤ a ∧ N9CutChain cut good (fwEval A s k) hit fs W Z ∧
      IsClosed Z ∧ topologicalKrullDim Z ≤ 0 ∧
      (∀ x, hit x → (fwEval A s k x ∈ Z ↔ fwEval A s k x ∈ W)) ∧
      (∀ x, x ∈ S ↔ fwEval A s k x ∈ Z) ∧ T = S.filter hit ∧
      (∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ hit x) ∧ T.card ≤ S.card ∧
      Z = V fs ∧
    (∀ (p q : List ↥(Q484.Projection.ProjectiveChart.grading I L 1)), fs = p ++ q → (V p).Nonempty → Pure (V p) (a - p.length)) ∧
    (Z.Nonempty → fs.length = a) ∧
    (Z = ∅ → ∀ x : fwBase A s k, x ∈ W → (∀ f ∈ fs, x ∈ cut f) → False) ∧
    (a = 0 → fs = [] ∧ Z = W) ∧
    (∀ (p q : List ↥(grading I L 1)) (f : grading I L 1), fs = p ++ (f :: q) →
      ∀ C ∈ irreducibleComponents (V p),
        ¬ ((Subtype.val : V p → fwBase A s k) '' C ⊆ cut f) ∧
        ∀ z : fwBase A s k, closure ({z} : Set (fwBase A s k)) =
          (Subtype.val : V p → fwBase A s k) '' C → z ∉ cut f) := by
  intro L _ K _ _ _ _ A s k hM symmetric
  obtain ⟨n, e₀, hc₀, he₀, heights⟩ := symmetric
  letI : IsClosedImmersion e₀ := hc₀
  exact ⟨n, e₀, hc₀, he₀, heights,
    n9ActualProductBaseChangedAvoidance (I := Fin n) A s k hM e₀ he₀⟩
