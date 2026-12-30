import Q484.Local.DiscReceivingRows
import Q484.PositiveSection.ZeroTupleCoord

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Geometry Q484.Readout Q484.Division Q484.Main Q484.PositiveSection Q484.Local
open scoped CategoryTheory.MonObj Classical NumberField
set_option maxHeartbeats 2500000
theorem Q484.Local.u10FullTaylorShearedPoint :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Geometry Q484.Readout Q484.Division Q484.Main Q484.PositiveSection Q484.Local in
open scoped CategoryTheory.MonObj Classical NumberField in
∀ {K F L : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [NontriviallyNormedField L] [Algebra K L]
  {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
  {base : fieldSource K ⟶ E.total} {«ι» : Type} [Fintype «ι»]
  (C : RegularChart E.total base «ι»)
  (label : (Fin n → ZMod N) →+ fieldRows E.total F)
  (Q : fieldRows E.total F) (b : Fin n → ZMod N)
  (accept : FullGrid (Fin n) N → Prop) (H : ℝ), 1 ≤ H →
  ∀ (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F))),
    ¬ p ∣ N →
    ∀ (σ : F →ₐ[K] L) (lift : receiveField F p place v →+* L),
    (∀ a, ‖lift a‖ = ‖a‖) →
    (∀ a, lift (algebraMap F _ a) = σ a) →
    (∀ y, accept y → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E σ (gridBlock 0 label y j))) →
    (∀ y, accept (discShear b y) → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E σ (gridBlock Q label y j))) →
    ∀ y, accept (discShear b y) →
    let r := discShear b y
    let embed := algebraMap F (receiveField F p place v)
    ∃ hz : chartKeep C 0 label r, ∃ hQ : chartKeep C Q label y,
      (∀ j u, lift (embed (zeroTupleCoord C label r (.inr (j,u)))) =
        σ (sectionValue C.U (C.coord u) (gridBlock 0 label r j).toMul.left (hz j))) ∧
      (∀ j u, ‖embed (sectionValue C.U (C.coord u)
        (gridBlock Q label y j).toMul.left (hQ j))‖ ≤ H) ∧
      (∀ i, ‖embed (zeroTupleCoord C label r i)‖ ≤ H) ∧
      ∀ {Vars : Type} (mark : Vars → receiveField F p place v) (w : Vars → ℝ),
        (∀ i, ‖mark i‖ ≤ w i) →
        ∀ i, ‖Sum.elim mark (fun j => embed (zeroTupleCoord C label r j)) i‖ ≤
          Sum.elim w (fun _ => H) i := by
  intro K F L _ _ _ _ _ _ _ A E n N _ base «ι» _ C label Q b accept H hH
  intro p _ place _ _ v hn σ lift hiso hcompat rows₀ rowsQ y hy r embed
  obtain ⟨hz,hzval⟩ := grid_sections C σ 0 label r (rows₀ r hy)
  obtain ⟨hQ,hQval⟩ := grid_sections C σ Q label y (rowsQ y hy)
  have eqnorm (a : F) : ‖embed a‖ = ‖σ a‖ := by
    rw [← hiso (embed a)]
    exact congrArg norm (hcompat a)
  have hcoord (i : Unit ⊕ (Option (Fin n) × «ι»)) :
      ‖embed (zeroTupleCoord C label r i)‖ ≤ H := by
    refine zeroTupleCoordReceive C label p place v hn r hH ?_ i
    intro keep j u
    exact (eqnorm _).trans_le (hzval j u)
  refine ⟨hz,hQ,?_,?_,hcoord,?_⟩
  · intro j u
    rw [zeroTupleCoord, dif_pos hz]
    exact hcompat _
  · intro j u
    exact (eqnorm _).trans_le (hQval j u)
  · intro Vars mark w hmark i
    cases i with
    | inl a => exact hmark a
    | inr a => exact hcoord a
