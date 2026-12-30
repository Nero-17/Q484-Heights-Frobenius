import N9FWOverActual
import N9FWPowerActual
import N9FWKernelTransport

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 600000 in
theorem Q484.Local.n9FixedProductReverseKernelEta555 :
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry in
open AlgebraicGeometry.Scheme.IdealSheafData Q484.Local in
open scoped CategoryTheory.MonObj Classical in
∀ {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (W : Set (fwBase A s k)) (a : ℕ)
    (hw : IsClosed W) (hi : IsIrreducible W) (hd : topologicalKrullDim W = a)
    («η» : fwBase A s k) (hη : closure ({«η»} : Set (fwBase A s k)) = W)
    (d : fwBase A s k → ℕ),
    letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
    letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
    let B := fwRepresentedBase A s k
    let I := vanishingIdeal (X := fwBase A s k) ⟨W, hw⟩
    let Z := Over.mk (I.subschemeι ≫ B.hom)
    let j : Z ⟶ B := Over.homMk I.subschemeι rfl
    let E := (fwProductEquiv A s k).symm.trans (fwPointEquiv A s k)
    ∀ (N : ℕ) (_hN : 0 < N) (b : fieldSource L ⟶ B)
      (T : Finset (Fin k → (Over.mk s ⟶ A.variety)))
      (_hT : ∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ ∀ i, x i ^ N = (E.symm b) i ^ N)
      (_hcard : T.card ≤ d «η» * N^(2*a)),
      (∀ y, y ∈ T.map E.toEmbedding ↔ (∃ z : fieldSource L ⟶ Z, z ≫ j = y) ∧
        ∃ v : fieldSource L ⟶ B, v^N = 1 ∧ y = b * v) ∧
      (T.map E.toEmbedding).card ≤ d «η» * N^(2*a) := by
  intro K L _ _ _ _ _ A s k W a hw hi hd «η» _hη d
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
  let B := fwRepresentedBase A s k
  let I := vanishingIdeal (X := fwBase A s k) ⟨W, hw⟩
  let Z := Over.mk (I.subschemeι ≫ B.hom)
  let j : Z ⟶ B := Over.homMk I.subschemeι rfl
  let E := (fwProductEquiv A s k).symm.trans (fwPointEquiv A s k)
  dsimp only
  intro N _hN b T hT hcard
  obtain ⟨mono, _, _, _, _, _, support⟩ := n9_fw_over_actual A s k W a hw hi hd
  haveI : Mono j := mono
  refine ⟨?_, by simpa only [Finset.card_map] using hcard⟩
  intro y
  have mem : y ∈ T.map E.toEmbedding ↔ E.symm y ∈ T := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · exact fun h => ⟨E.symm y, h, E.apply_symm_apply y⟩
  have supp : fwEval A s k (E.symm y) ∈ W ↔ ∃ z : fieldSource L ⟶ Z, z ≫ j = y := by
    change (E (E.symm y)).left (⊥ : PrimeSpectrum L) ∈ W ↔ _
    rw [E.apply_symm_apply, support]
    constructor
    · exact fun h => h.exists
    · rintro ⟨z, hz⟩
      exact ⟨z, hz, fun w hw' => (cancel_mono j).mp (hw'.trans hz.symm)⟩
  have powers : ∀ x : fieldSource L ⟶ B, E.symm (x ^ N) = (E.symm x) ^ N :=
    fun x => (fwPowerActual A s k).2.2.2.1 x N
  have powiff : y ^ N = b ^ N ↔ ∀ i, (E.symm y) i ^ N = (E.symm b) i ^ N := by
    rw [← E.symm.injective.eq_iff, powers, powers]
    exact funext_iff
  rw [mem, hT, supp, ← powiff, fwKernelFiber]
