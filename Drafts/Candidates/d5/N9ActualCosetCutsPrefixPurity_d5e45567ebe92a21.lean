import Mathlib
import JMapSevenN9FiniteCosetCuts
import N9ActualProductMilneTerminal
import N9ReducedFullChartPrefixPurity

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
theorem Q484.Local.n9ActualCosetCutsPrefixPurity :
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
    (a = 0 → fs = [] ∧ Z = W) := by
  intro L I _ _ K _ _ _ _ A s k hM e _ he W hw hi a hd N hN b
  let := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  let B := n9FWActualAbelian A s k
  let mulMap := (B.multiplication (N : ℤ)).left
  let hfin : AlgebraicGeometry.IsFinite mulMap := (n9ActualProductMilneTerminal A s k N hM hN).2.2
  obtain ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard⟩ :=
    n9FiniteCosetCuts A s k N hN hfin b W hw a hd.le e he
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
  have hlast : Z = V fs := by
    have h : V fs = Z := suffix fs [] W (by simpa only [List.append_nil] using hchain)
    exact h.symm
  refine ⟨fs,Z,S,T,hlen,hchain,hZ,hdZ,hkeep,hS,hT,hmem,hcard,hlast,?_⟩
  refine n9ReducedFullChartPrefixPurity B.variety.hom mulMap e W a fs Z hlen hlast hdZ ?_ ?_ hw
  · intro _
    refine ⟨hd, ?_⟩
    intro C hC
    let : IrreducibleSpace ↥W := Subtype.irreducibleSpace hi
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
    subst C
    let eW : ↥(Set.univ : Set ↥W) ≃ₜ ↥W :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Set.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    exact (IsHomeomorph.topologicalKrullDim_eq eW eW.isHomeomorph).trans hd
  · intro p q f hp
    have hc := suffix p (f :: q) W (by rw [← hp]; exact hchain)
    have hdrop : topologicalKrullDim ↥(V p ∩ cut f : Set (fwBase A s k)) < topologicalKrullDim (V p) :=
      hc.2.2.2.2.1
    have hV : V (p ++ [f]) = (V p ∩ cut f : Set (fwBase A s k)) := by
      unfold V
      rw [List.foldl_append] <;> rfl
    change topologicalKrullDim (V (p ++ [f])) < topologicalKrullDim (V p)
    rw [hV]
    exact hdrop
