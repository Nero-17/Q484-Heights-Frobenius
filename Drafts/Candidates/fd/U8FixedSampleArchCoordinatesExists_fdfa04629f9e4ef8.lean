import Q484.MixedFull.MarkedArchCoords
import Q484.MixedFull.MarkedArchScale
open CategoryTheory AlgebraicGeometry NumberField Finset Q484.Geometry Q484.Readout Q484.Local Q484.Division Q484.ReceivingFull Q484.PositiveSection Q484.Scales Q484.Mixed
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem u8FixedSampleArchCoordinatesExists : (open CategoryTheory AlgebraicGeometry NumberField Finset Q484.Geometry Q484.Readout Q484.Local Q484.Division Q484.ReceivingFull Q484.PositiveSection Q484.Scales Q484.Mixed in
open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {n dim N : ℕ} [NeZero N]
    {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hpure : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (Q : vectorPoints E T F) (m height c : ℕ)
    (S : Finset (FullGrid (Fin n) N)) (hne : S.Nonempty)
    (hcard : S.card = ⌈smoothR m^31⌉₊^2)
    (archQ : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (hh : ∀ w x, archQ w x → rowHeight C Q.1 pureLabel x w.embedding ≤ (N:ℝ)^height)
    (hB : (N:ℝ)^height ≤ Real.exp (smoothR m ^ 2)),
    let proj := fun (s : Bool) (y : FullGrid (Fin n) N) => if s then ((0 : Fin N),y.2) else y
    let both := fun sw : Bool × InfinitePlace F => fun y => archQ sw.2 (proj sw.1 y)
    let sample := S.map (mixedHeightLift T)
    let bad := fun v : InfinitePlace F => markedBad (T := T) (fun s => both (s,v))
    let Z := fun (y : FullGrid (Fin n ⊕ T) N) (i : Option (Fin dim)) => (gridBlock Q label y (i.map e)).1
    (∀ v (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad v).card ≤ c) →
    sample.Nonempty ∧ sample.card = ⌈smoothR m^31⌉₊^2 ∧
    (∀ (v : InfinitePlace F) (s : Bool) z, both (s,v) z →
      rowHeight C (if s then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp (smoothR m ^ 2)) ∧
    (∀ v y, y ∉ bad v → ∀ (hy : mixedKeep C (Z y)) i t,
      ‖v.embedding (sectionValue C.U (C.coord t) (Z y i).toMul.left (hy i))‖ ≤ Real.exp (smoothR m ^ 2)) ∧
    ∀ (v : InfinitePlace F) (x : FullGrid (Fin n ⊕ T) N),
      (sample.filter fun y => ∃ (hy : mixedKeep C (Z (x+y))), ∃ i t,
        Real.exp (smoothR m ^ 2) < ‖v.embedding (sectionValue C.U (C.coord t)
          (Z (x+y) i).toMul.left (hy i))‖).card ≤ c) := by
  intro K F _ _ _ _ V E n dim N _ T ρ _ _ _ base e C label pureLabel hpure Q m height c S hne hcard archQ hh hB
  intro proj both sample bad Z hbad
  have ha : ∀ (v : InfinitePlace F) (s : Bool) z, both (s,v) z →
      rowHeight C (if s then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp (smoothR m ^ 2) := by
    intro v s z hz
    cases s
    · exact (hh v z hz).trans hB
    · change rowHeight C 0 pureLabel z v.embedding ≤ _
      rw [zeroArchHeight C Q.1 pureLabel z v.embedding]
      exact (hh v ((0 : Fin N), z.2) hz).trans hB
  have hc := markedArchCoords e C label pureLabel hpure Q both (fun _ => smoothR m ^ 2) ha
  refine ⟨hne.map (mixedHeightLift T), ?_, ha, hc, ?_⟩
  · change (S.map (mixedHeightLift T)).card = _
    rw [Finset.card_map, hcard]
  · intro v x
    refine (Finset.card_le_card ?_).trans (hbad v x)
    intro y hy
    obtain ⟨hmem, keep, i, t, ht⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    by_contra h
    exact (not_lt_of_ge (hc v (x+y) h keep i t)) ht

end Q484.Mixed
