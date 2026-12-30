import U10FixedComplexPeriodRow
import U10OrbitFrequencyTransport
import Q484.QuantFull.UniformRowsAt
import Q484.QuantFull.DyadicTowerHeight

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Main Q484.Stopping Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed Q484.Smooth Matrix
open Q484.Quant Q484.Corners Q484.Tensor Q484.QuantTheta Q484.ChartPhysical
open Q484.Division Q484.Local Q484.ChartFull Q484.Scales Q484.PositiveSection
open Q484.Projection Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Spread Q484.Arch
open Q484.ReceivingFull Q484.CompareFull Q484.Tubes Q484.FourierCut
open Q484.MovingCompare NumberField
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

private theorem u10CompareRootFamilies {L : Type} [Field L] {N d : ℕ} [NeZero N]
    {J : Type} (σ τ : L →+* ℂ) (z w : L)
    (hz : σ z = ZMod.stdAddChar (1 : ZMod N)) (hr : z ^ N = 1)
    (hw : τ w = ZMod.stdAddChar (1 : ZMod N))
    (χ ψ : J → Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Lˣ)
    (hχ : ∀ j x y, (χ j x y : L) = z ^ (dotProduct x.toAdd y.toAdd).val)
    (hψ : ∀ j x y, (ψ j x y : L) = w ^ (dotProduct x.toAdd y.toAdd).val) :
    ∃ κ : (ZMod N)ˣ, τ z = ZMod.stdAddChar κ.val ∧ w ^ κ.val.val = z ∧
      ∀ j x y, (χ j x y : L) = (ψ j x y : L) ^ κ.val.val := by
  obtain ⟨κ,hκ,_⟩ := shiftStandardUnit σ z hr (divisionRoot_exp σ z hz) τ
  obtain ⟨w',hw',e,_⟩ := globalSignedRoot_exists κ τ z hκ
  have same : w = w' := τ.injective (hw.trans hw'.symm)
  have back : w ^ κ.val.val = z := by rw [same,e]
  refine ⟨κ,hκ,back,?_⟩
  intro j x y
  rw [hχ,hψ,← back,← pow_mul,← pow_mul,mul_comm]

/-- U10 bridge at UniformPhysicalCosts:103–126. Substitute the original layer
and period rows for L,Q,a,rows,rel,complete and its chart estimate for hr.
The restriction of the fixed embedding, not the input character embedding,
selects the polynomial family. Its height bounds feed the costs call and
its orbit estimates feed the run call. The parent still needs he, hsample
and LocalModel; no assertion about those inputs is made here. -/
theorem u10FixedRowOrbitPolynomial {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] (L : IntermediateField K Ω)
    [FiniteDimensional K L] [IsGalois K L]
    (R : E.points) (per : Periods E R n)
    (m k p l : ℕ) [NeZero (m^(k+1))] (hp : ¬ p ∣ m^(k+1))
    (β : Type) [Fintype β] (σ₀ : L →ₐ[ℚ] ℂ) (imag : K)
    (hbase : ∀ z : K, σ₀ (algebraMap K L z) = algebraMap K ℂ z)
    (him : σ₀ (algebraMap K L imag) = Complex.I)
    (chars : SameLevelCharacters (m^(k+1)) (k+1) l β σ₀.toRingHom)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (complete : ∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ)
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod (m^(k+1))) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per (m^(k+1)) L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ))
    {dim : ℕ} {chartIdx : Type} [Fintype chartIdx] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base chartIdx)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ Empty) (e : Fin l ≃ Letter (Fin n ⊕ Empty))
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (target : ℝ) (s d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b aux : ℕ)
    (S : AddSubgroup ((Fin (k+1) → Fin l) → ZMod (m^(k+1))))
    (hr : uniformRowsAt (L := Ω) E C per.e per.exp t bix e per.u 0 D
      target s (k+1) d α b m aux) :
    let layerNF : NumberField L := Q484.Upper.towerNumberField K L
    let N := m^(k+1)
    let G := Multiplicative (Fin l → ZMod N)
    let q : Fin (k+1) × β → G → Fin l → ZMod N := divisionQ
    let σ := Unit ⊕ (Option (Fin dim) × chartIdx)
    let v := Sum.elim (t per.u) (0 : Empty → ℂ)
    let Ψ := LinearMap.toMatrix' (per.e.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix v).submatrix e e)ᵀ
    let r := smoothR m
    let H := (m:ℝ)*r^(d+3)
    let P := precision α.val m aux
    let len := ⌈P * r ^ towerCutExponent s d b⌉₊
    let im := algebraMap K L imag
    ¬ p ∣ N ∧ ∃ ρ₀ : ↥reps,
      (∀ z : L, ρ₀.val z = algebraMap Ω ℂ (z : Ω)) ∧ ρ₀.val im = Complex.I ∧
      ∃ (ζ₀ ζ : L) (χ₀ χ : Fin (k+1) × β → G → G →* Lˣ) (κ₀ : (ZMod N)ˣ),
        σ₀ ζ₀ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ₀ ^ N = 1 ∧
        ρ₀.val ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
        ρ₀.val ζ₀ = ZMod.stdAddChar κ₀.val ∧ ζ ^ κ₀.val.val = ζ₀ ∧
        (∀ j x y, (χ₀ j x y : L) = ζ₀ ^ (dotProduct (q j x) y.toAdd).val) ∧
        (∀ j x y, (χ j x y : L) = ζ ^ (dotProduct (q j x) y.toAdd).val) ∧
        (∀ j x y, (χ₀ j x y : L) = (χ j x y : L) ^ κ₀.val.val) ∧
        (∀ j, Function.Injective (χ j)) ∧ (∀ j x y, χ j (x*y) = χ j x * χ j y) ∧
        let Q₀ : vectorPoints E Empty L := (Q ρ₀,0)
        let label := u10VectorLabel E (a ρ₀)
        let layerAct := vectorAction E Empty L
        N • Q₀ = vectorMarked E Empty (R,0) ∧
        ∃ (hi : Function.Injective label)
          (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
          (hf : ∀ gal : L ≃ₐ[K] L, gal • (N • Q₀) = N • Q₀)
          (bits : ℕ) (bad : Finset (FullGrid (Fin n ⊕ Empty) N))
          (poly : BoundedFrequency l m → MvPolynomial σ L),
          (bits:ℝ) ≤ H ∧ bad.card * ⌊r⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ Empty) N) ∧
          (∀ y ∉ bad, mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q₀ label y (j.map bix)).1)) ∧
          (∀ w, (poly w).totalDegree ≤ ⌊H⌋₊) ∧
          (∀ w j, ∃ c u : ℤ, (2 : L)^bits * (poly w).coeff j = (c:L) + (u:L)*im) ∧
          (∀ w (τ : L →+* ℂ), Real.log (1 + ∑ j ∈ (poly w).support, ‖τ ((poly w).coeff j)‖) ≤ H) ∧
          jointEnvelope (K := ↥L) (fun z => ∃ w j, (poly w).coeff j = z) (2*H) ∧
          (∀ (τ : L →+* ℂ) w j, ‖τ ((poly w).coeff j)‖ ≤ Real.exp (2*H)) ∧
          (∀ (v : FinitePlace L) w j, v ((poly w).coeff j) ≤ (v ((2:L)^bits))⁻¹) ∧
          let vals := fun freq : BoundedFrequency l m =>
            let b₁ := fun y : FullGrid (Fin n ⊕ Empty) N => letterCoeff (poly freq)
              (mixedCoordinates bix (mixedDirectionIndex bix e) C D ((y.1.val : L) / N)
                (fun i => (gridBlock Q₀ label y (i.map bix)).1))
            let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix e freq)
              (fun i => (pureColumnWeight bix e freq i : L))
            let tor := fun y => torusJet (gridTorus label Q₀ y) (sourceTorusFreq e freq)
              (fun i => (gridWeight e (sourceTorusFreq e freq) i : L))
            fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
          (∀ w y, y ∉ bad → ∀ j : Fin l → ℕ, (∑ i, j i) < jetOrder m →
            ‖ρ₀.val (vals w y j) - mixedMode e M w y j‖ ≤ (2:ℝ)^(-((m:ℝ)*r^target))) ∧
          let perm := fullGridPerm label hi ho Q₀ hf
          let act := globalLetter label hi ho Q₀ hf
          let row := fun y : FullGrid (Fin n ⊕ Empty) N => globalRow y.1.val y.2.1 y.2.2
          ∀ ρ : ↥reps, U10VectorPeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ) ∧
            ∃ (gal : L ≃ₐ[K] L) (κ : (ZMod N)ˣ),
              ρ.val = orbitEmbedding ρ₀.val gal ∧
              (∀ δ : L ≃ₐ[K] L, ρ.val = orbitEmbedding ρ₀.val δ → δ = gal) ∧
              ρ.val ζ = ZMod.stdAddChar κ.val ∧
              (∀ j x y (z : ℤ), ρ.val ((χ j x y : L)^z) =
                ZMod.stdAddChar (κ.val * dotProduct (q j x) y.toAdd)^z) ∧
              (∀ w C₀, towerCutExponent s d b + 41 ≤ C₀ →
                RawOrbit e label hi ho Q₀ hf (jetOrder m) m len ⌊r⌋₊ gal ρ.val.toRingHom M
                  (vals w) ((2:ℝ)^(-(P*r^(2:ℝ)))) ((2:ℝ)^(P*r^C₀))) ∧
              let g := reindexUnit e (act gal)
              let q' := globalFrequencies κ (↑g⁻¹) q
              (∀ y, g.val.mulVec (row y ∘ e) = row (perm gal y) ∘ e) ∧
              (∃ h : Subtype (allowedLabels β (S : Set ((Fin (k+1) → Fin l) → ZMod N))) ≃
                Subtype (allowedLabels β (relabelGroup g S : Set ((Fin (k+1) → Fin l) → ZMod N))),
                ∀ z, (h z).val = globalRelabel κ g.val z.val) ∧
              ∀ j, Function.Bijective (q' j) ∧
                ∀ x y (z : ℤ), ρ.val ((χ j x (Multiplicative.ofAdd (row y ∘ e)) : L)^z) =
                  ZMod.stdAddChar (dotProduct (q' j x) (row (perm gal y) ∘ e))^z := by
  intro layerNF N G q σ v Ψ M r H P len im
  have srchnp := u10FixedComplexPeriodRow E Ω L R per m k p l hp β σ₀ imag hbase him chars reps complete Q a rows rel
  have hnp := srchnp.1
  refine Exists.elim (srchnp.2) ?_
  intro ρ₀ restρ₀
  have restriction := restρ₀.1
  have hiI := restρ₀.2.2.1
  refine Exists.elim (restρ₀.2.2.2) ?_
  intro w restw
  have hw := restw.1
  have root := restw.2.1
  have marked := restw.2.2.1
  have hdiv := restw.2.2.2.1
  have hlab := restw.2.2.2.2.1
  have inj := restw.2.2.2.2.2.1
  have onto := restw.2.2.2.2.2.2.1
  have fix := restw.2.2.2.2.2.2.2
  have srcψ := divisionCharacter l ρ₀.val.toRingHom w hw root
  refine Exists.elim (srcψ) ?_
  intro ψ restψ
  have hψ := restψ.1
  have mul := restψ.2.1
  have val := restψ.2.2
  have fixedChars : SameLevelCharacters N (k+1) l β ρ₀.val.toRingHom :=
    ⟨w,hw,root,fun _ => ψ,divisionQ_bijective,fun _ => hψ,divisionQ_mul,
      fun _ => mul,fun _ => val⟩
  have srcζ := u10OrbitFrequencyTransport E Ω R per N L (k+1) l β ρ₀.val fixedChars reps ρ₀.property e Q a rows rel complete S
  refine Exists.elim (srcζ) ?_
  intro ζ restζ
  refine Exists.elim (restζ) ?_
  intro χ restχ
  have hζ := restχ.1
  have hN := restχ.2.1
  have hχ := restχ.2.2.2.1
  have hmul := restχ.2.2.2.2.2.1
  have hval := restχ.2.2.2.2.2.2.1
  have hgrid := restχ.2.2.2.2.2.2.2.2
  have srcζ₀ := chars
  refine Exists.elim (srcζ₀) ?_
  intro ζ₀ restζ₀
  have hζ₀ := restζ₀.1
  have root₀ := restζ₀.2.1
  refine Exists.elim (restζ₀.2.2) ?_
  intro χ₀ restχ₀
  have val₀ := restχ₀.2.2.2.2
  have srcκ₀ := u10CompareRootFamilies σ₀.toRingHom ρ₀.val.toRingHom ζ₀ ζ hζ₀ root₀ hζ χ₀ χ val₀ hval
  refine Exists.elim (srcκ₀) ?_
  intro κ₀ restκ₀
  have hκ₀ := restκ₀.1
  have back := restκ₀.2.1
  have changeChar := restκ₀.2.2
  refine ⟨hnp,ρ₀,restriction,hiI,ζ₀,ζ,χ₀,χ,κ₀,hζ₀,root₀,hζ,hN,hκ₀,back,val₀,hval,
    changeChar,hχ,hmul,?_⟩
  intro Q₀ label layerAct
  have srchmarked := hgrid
  have hmarked := srchmarked.1
  refine Exists.elim (srchmarked.2) ?_
  intro hi resthi
  refine Exists.elim (resthi) ?_
  intro ho restho
  refine Exists.elim (restho) ?_
  intro hf resthf
  have transport := resthf
  refine Exists.elim (hr.2.2.2.2.2.2.2) ?_
  intro bits restbits
  refine Exists.elim (restbits) ?_
  intro bad restbad
  have hbits := restbad.1
  have hbad := restbad.2.1
  have srckeep := restbad.2.2 (F := ↥L) ρ₀.val restriction im hiI label hlab Q₀ inj onto fix hdiv
  have keep := srckeep.1
  refine Exists.elim (srckeep.2) ?_
  intro poly restpoly
  have hpoly := restpoly
  have srchd := dyadicTowerHeight poly bits im (dyadicTowerI ρ₀.val hiI) hbits
    (fun w => (hpoly w).1) (fun w => (hpoly w).2.1) (fun w => (hpoly w).2.2.1)
  have hd := srchd.1
  have hjoint := srchd.2.1
  have harch := srchd.2.2.1
  have hfin := srchd.2.2.2
  refine ⟨marked,hi,ho,hf,bits,bad,poly,hbits,hbad,keep,hd,
    fun w => (hpoly w).2.1,fun w => (hpoly w).2.2.1,hjoint,harch,hfin,?_⟩
  intro vals
  refine ⟨fun w => (hpoly w).2.2.2.1,?_⟩
  intro perm act row ρ
  have srcperiod := transport ρ
  have period := srcperiod.1
  refine Exists.elim (srcperiod.2) ?_
  intro gal restgal
  refine Exists.elim (restgal) ?_
  intro κ restκ
  have hgal := restκ.1
  have unique := restκ.2.1
  have hκ := restκ.2.2.1
  have powers := restκ.2.2.2.1
  have move := restκ.2.2.2.2.1
  have relabel := restκ.2.2.2.2.2.1
  have freq := restκ.2.2.2.2.2.2
  refine ⟨period,gal,κ,hgal,unique,hκ,powers,?_,?_⟩
  · intro w C₀ hc
    rw [hgal]
    exact (hpoly w).2.2.2.2 C₀ hc gal
  · intro g qnew
    refine ⟨move,relabel,?_⟩
    intro j
    refine Exists.elim (freq j) ?_
    intro bij laws
    exact ⟨bij,laws.2.1⟩

#print axioms u10FixedRowOrbitPolynomial
end
end Q484.OneEquation
