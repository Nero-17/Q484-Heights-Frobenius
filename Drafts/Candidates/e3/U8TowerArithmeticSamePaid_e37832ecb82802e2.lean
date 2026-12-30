import Q484.MixedFull.TowerArithmeticBare
import Q484.Local.ReceivingCost

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000


theorem u8TowerArithmeticSamePaid : (open CategoryTheory AlgebraicGeometry Filter Q484.ChartPhysical Q484.Division Q484.Local Q484.ChartFull Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout Q484.ReceivingFull Q484.Main Q484.Mixed Q484.CompareFull Q484.QuantTheta Q484.Tubes Q484.FourierCut Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain Q484.General in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n dim l N : ℕ} [NeZero N]
    {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (m d c w : ℕ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (sample : Finset (FullGrid (Fin n ⊕ T) N))
    (hs : sample.Nonempty) (hcard : sample.card = ⌈smoothR m^31⌉₊^2)
    (accept : Bool → ↥(receivingPlaces F v₀) → FullGrid (Fin n) N → Prop)
    (other : Bool → FinitePlace F → FullGrid (Fin n) N → Prop)
    (paid weight : FinitePlace F → ℝ) (Hf B : ℝ)
    (hweight : ∀ s, coefficientCost s weight (fun _ => 0) ≤ Hf - Real.log N)
    (hcap : Hf + Real.log (max 1 B) ≤ smoothR m^w)
    (hR : 5 ≤ smoothR m) (r : ℕ) (hw : r+r+1 ≤ w) (hw' : 41 ≤ r)
    (hheight : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple bix C label Q y i = z) (smoothR m^2))
    (ha' : ∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C (if b then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp (smoothR m^2)),
    let ok := fun sv : Bool × FinitePlace F => jointGood v₀ (accept sv.1) (other sv.1) sv.2
    let H₁ := fun v => paid v + receivingCost p (Real.log (max 1 B)) v
    (∀ v, 0 ≤ H₁ v) →
    (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) →
    (∀ (v : FinitePlace F) (s : Bool) z, ok (s,v) z →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel z) j t,
        v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel z j).toMul.left
          (keep j)) ≤ Real.exp (H₁ v)) →
    (∀ s, coefficientCost s H₁ (fun _ => 0) ≤ Hf + Real.log (max 1 B)) →
    let R := smoothR m
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let bound := (m:ℝ)*R^(d+3)
    let recvHeight := (m:ℝ)*R^(r+r+1)
    let bad := fun v : FinitePlace F => markedBad (T := T) (fun t => ok (t,v))
    let bad' := fun v : InfinitePlace F => markedBad (T := T) (fun t => arch (t,v))
    (∀ v (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad v).card ≤ c) →
    (∀ v (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad' v).card ≤ c) →
    (∀ [Fintype (BoundedFrequency l m)] (bits : ℕ) (poly : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ bound →
      (∀ w, (poly w).totalDegree ≤ ⌊bound⌋₊) →
      (∀ v : ↥(receivingPlaces F v₀), ∀ u j,
        ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm v))
          ((poly u).coeff j)‖ ≤ (2:ℝ)^bits) →
      let rows := fun freq : BoundedFrequency l m =>
        let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
          C D ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
        let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
          (fun i => (pureColumnWeight bix ιe freq i : F))
        let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
          (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
        fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      ∀ (w : ↥(receivingPlaces F v₀)) freq i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ jetOrder m →
      ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
        (rows freq i k)‖ ≤ (2:ℝ)^recvHeight) →
    (Hf + Real.log (max 1 B) ≤
      (Hf - Real.log N) + (Hf - Real.log N) + Real.log N + Real.log (max 1 B)) ∧
    towerArithmetic C bix ιe D p v₀ m d c w label Q) := by
  intro K F _ _ _ _ _ A E n dim l N _ T ρ _ _ _ base C bix ιe D p _ v₀ _ _
  intro m d c w label Q pureLabel hl arch sample hs hcard accept other paid weight Hf B
  intro hweight hcap hR r hw hw' hheight ha' ok H₁ hn hN hb hcost
  intro R σ bound recvHeight bad bad' hbad hbad' hrecv
  have hw0 : 0 ≤ Hf - Real.log N := by
    simpa [coefficientCost] using hweight ∅
  have hG : 0 ≤ Hf + Real.log (max 1 B) := by
    simpa [coefficientCost] using hcost ∅
  refine ⟨by linarith, ?_⟩
  have hR' : 1 ≤ R := by unfold R; linarith
  have h2 : R^2 ≤ R^w := pow_le_pow_right₀ hR' (by omega)
  have h0 : 0 ≤ R := zero_le_one.trans hR'
  refine ⟨pureLabel,ok,arch,recvHeight,sample,R^2,R^2,Hf + Real.log (max 1 B),H₁,hl,hs,hcard,
    by unfold recvHeight; positivity,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR' hw) (Nat.cast_nonneg _),
    sq_nonneg _,h2,h2,hG,hcap,hheight,sq_nonneg _,ha',hn,hN,hb,hcost,hbad,hbad',?_⟩
  intro ft bits poly hbits hdeg _ _ hfin
  exact hrecv bits poly hbits hdeg (fun v u j =>
    receiveFiniteDyadic p v₀ ((receivingIndex F v₀).symm v) (fun z => hfin z u j))
end Q484.QuantTheta
