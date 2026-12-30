import Mathlib
import JMapSevenN9FiniteCosetCuts
import N9ActualProductMilneTerminal
import N9ReducedFullChartPrefixPurity
import N9ActualCosetCutsPrefixPurity
import N9PureParentAvoidance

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
theorem Q484.Local.n9ActualCosetAllParentAvoidance :
∀ {L I : Type} [Field L] [Finite I] {K : Type} [Field K] [NumberField K] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (hM : A.MilneFiniteFlat)
    (e : (n9FWActualAbelian A s k).variety.left ⟶ space I L) [IsClosedImmersion e]
    (he : e ≫ projection I L = (n9FWActualAbelian A s k).variety.hom)
    (W : Set (fwBase A s k)) (hw : IsClosed W) (hi : IsIrreducible W)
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
  intro L I _ _ K _ _ _ _ A s k hM e _ he W hw hi a hd N hN b
  let := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  let B := n9FWActualAbelian A s k
  let mulMap := (B.multiplication (N : ℤ)).left
  obtain ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard,hlast,hpure,hfull,hempty,hzero⟩ :=
    n9ActualCosetCutsPrefixPurity A s k hM e he W hw hi a hd N hN b
  refine ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard,hlast,hpure,hfull,hempty,hzero,?_⟩
  let F := mulMap ≫ e
  let y := (fwPointEquiv A s k (CategoryTheory.Limits.Pi.lift b)).left ≫ F
  let good := fun f : grading I L 1 => f.val ≠ 0 ∧
    y (⊥ : PrimeSpectrum L) ∉ Proj.basicOpen (grading I L) f.val
  let cut := fun f : grading I L 1 =>
    F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
  let hit := fun x : Fin k → (Over.mk s ⟶ A.variety) => ∀ i, (x i)^N = (b i)^N
  let V := fun p : List ↥(grading I L 1) => p.foldl (fun Y f => Y ∩ cut f) W
  have suffix : ∀ (p q : List ↥(grading I L 1)) (Y : Set (fwBase A s k)),
      N9CutChain cut good (fwEval A s k) hit (p ++ q) Y Z →
      N9CutChain cut good (fwEval A s k) hit q (p.foldl (fun D f => D ∩ cut f) Y) Z := by
    intro p
    induction p with
    | nil => intro q Y hc; exact hc
    | cons f p ih =>
      intro q Y hc
      exact ih q (Y ∩ cut f) hc.2.2.2.2.2.2
  intro p q f heq C hC
  have hne : (V p).Nonempty := by
    obtain ⟨x, _⟩ := hC.1.nonempty
    exact ⟨x.val, x.property⟩
  have hp := hpure p (f :: q) heq hne
  have hl := hlen
  rw [heq, List.length_append, List.length_cons] at hl
  have hdim : a - p.length = (a - p.length - 1) + 1 := by omega
  rw [hdim] at hp
  have hc := suffix p (f :: q) W (heq ▸ hchain)
  apply n9PureParentAvoidance cut W fs p q f (a - p.length - 1) heq _ hp _ C hC
  · exact (Proj.basicOpen (grading I L) f.val).isOpen.isClosed_compl.preimage F.continuous
  · change topologicalKrullDim (V (p ++ [f])) < topologicalKrullDim (V p)
    have hv : V (p ++ [f]) = (V p ∩ cut f : Set (fwBase A s k)) := by
      unfold V
      rw [List.foldl_append] <;> rfl
    rw [hv]
    exact hc.2.2.2.2.1
