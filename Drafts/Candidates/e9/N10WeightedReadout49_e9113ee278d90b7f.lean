import Q484.JointCrystal.ManyArithmeticScalarSlice
import Q484.ExtensionsFull.Frob
import Q484.JointCrystal.ManyArithmeticSigned
open Q484.JointCrystal Q484.ExtensionsFull Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout Q484.Tensor Q484.Smooth Q484.Spectral Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem Q484.JointCrystal.n10WeightedReadout49 :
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
    ∀ (Y : V → (S → Fin L) → (F →ₐ[ℚ] ℂ) → SliceArray H b N s ℂ)
      {err P R β η : ℝ},
      Z = actual →
      (∀ a c, ‖σ (actual a c) - Y v x σ a c‖ ≤ err) →
      0 ≤ err →
      Real.sqrt (Fintype.card (ReadIndex H b N s)) * err ≤ (2:ℝ)^(-(P * R^(β+η+4))) →
      (∀ j : ReadIndex H b N s,
        ‖stationRead (sliceRead H b N s) j.1 j.2 (sliceVector (Z.map σ)) -
          stationRead (sliceRead H b N s) j.1 j.2 (sliceVector (Y v x σ))‖ ≤ err) ∧
      ‖sliceVector (Z.map σ) - sliceVector (Y v x σ)‖ ≤ (2:ℝ)^(-(P * R^(β+η+4))) := by
  intro F V S C₀ I _ _ _ _ _ _ H b N s h L slot op out input scalar v x σ Z actual
    Y err P R β η same entry herr₀ herr
  rw [same]
  constructor
  · intro j
    rw [stationRead_sliceRead, stationRead_sliceRead]
    let coord := sliceCoords H b N s j
    exact entry (coord.1,coord.2.1) coord.2.2
  · exact (sliceVector_error (actual.map σ) (Y v x σ) herr₀ entry).trans herr
