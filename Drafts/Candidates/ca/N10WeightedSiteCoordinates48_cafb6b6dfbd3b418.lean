import Q484.JointCrystal.ManyArithmeticScalarSlice
import Q484.ExtensionsFull.Frob
import Q484.JointCrystal.ManyArithmeticSigned
open Q484.JointCrystal Q484.ExtensionsFull Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout Q484.Tensor Q484.Smooth Q484.Spectral Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem Q484.JointCrystal.n10WeightedSiteCoordinates48 :
    ∀ {F V S C₀ I : Type} [Field F] [NumberField F] [Fintype C₀] [DecidableEq C₀]
    [Fintype I] [DecidableEq I] {H b N s h L : ℕ}
    (slot : Option (Letter C₀) → S)
    (op : V → Fin (b*s) × Bool → Matrix I I (MvPolynomial S F))
    (out : V → Matrix (sliceEndpoint H b N s) I F)
    (input : V → Matrix I (sliceEndpoint H b N s) F)
    (scalar : V → F) (v : V) (x : S → Fin L) (σ : F →ₐ[ℚ] ℂ),
    let Z : SliceArray H b N s F := scalar v • (sliceMatrix (op v) word
      (manyScalarPolynomial F C₀ S h slot • (out v).map MvPolynomial.C)
      ((input v).map MvPolynomial.C)).map (MvPolynomial.eval fun i => ((x i).val : F))
    let actual : SliceArray H b N s F := scalar v • sliceMatrix
      (fun z => (op v z).map (MvPolynomial.eval fun i => ((x i).val : F))) word
      (((manyWordWeight (x ∘ slot) (fun _ : Fin (2*h) => (none,0,0))) : F) • out v) (input v)
    Z = actual ∧
    (∀ a c, sliceRead H b N s a c (sliceVector (Z.map σ)) = σ (actual a c)) ∧
    ∀ j : ReadIndex H b N s,
      stationRead (sliceRead H b N s) j.1 j.2 (sliceVector (Z.map σ)) =
        σ (readMatrix actual j) := by
  intro F V S C₀ I _ _ _ _ _ _ H b N s h L slot op out input scalar v x σ Z actual
  have same : Z = actual := by
    unfold Z actual
    rw [many_scalar_slice_grid]
  refine ⟨same, ?_, ?_⟩
  · intro a c
    rw [same]
    exact sliceRead_apply (actual.map σ) a c
  · intro j
    rw [same, stationRead_sliceRead]
    rfl
