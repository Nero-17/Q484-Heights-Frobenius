import N9CommonGenericCoefficient
import N9SpecifiedStalkInputs
import N9AffineStalkGerm
import N9SamePointParentSum

namespace Q484.Local

theorem n9ActualParentStalkSum : ∀ {ι Y : Type} [TopologicalSpace Y] [T0Space Y]
    (η : Y) (D H : Set Y) (hη : closure ({η} : Set Y) = D) (hcut : D ⊆ H)
    (P : Finset ι) (V : ι → Set Y) [DecidablePred (fun i => η ∈ V i)]
    (hclosed : ∀ i ∈ P, IsClosed (V i)) (n l : ι → ℕ) (total : ℕ)
    (hstep : total = ∑ i ∈ P, n i * l i) (hn : ∀ i ∈ P, 0 < n i)
    (hoff : ∀ i ∈ P, η ∉ V i → l i = 0),
    let C := P.filter (fun i => η ∈ V i)
    ∀ (X : ↥C → AlgebraicGeometry.Scheme.{0})
      (j : ∀ i, X i → Y) (hj : ∀ i, Set.range (j i) = V i.val)
      (U : ∀ i, (X i).Opens) (hu : ∀ i, AlgebraicGeometry.IsAffineOpen (U i))
      (x : ∀ i, ↥(U i)) (hx : ∀ i, closure ({j i (x i).val} : Set Y) = D),
      let A := fun i : ↥C => ↥((X i).presheaf.obj (Opposite.op (U i)))
      let R := fun i : ↥C => ↥((X i).presheaf.stalk (x i).val)
      let p := fun i : ↥C => (hu i).primeIdealOf (x i)
      ∀ [∀ i, IsDomain (A i)] [∀ i, IsNoetherianRing (A i)]
        (a : ∀ i, A i) (ha : ∀ i, a i ≠ 0),
        let I := fun i : ↥C => Ideal.span ({a i} : Set (A i))
        ∀ (E : ∀ i, Set ↥(PrimeSpectrum.zeroLocus (I i : Set (A i))))
          (hE : ∀ i, E i ∈ irreducibleComponents ↥(PrimeSpectrum.zeroLocus (I i : Set (A i))))
          (hp : ∀ i, (p i).asIdeal ∈ (I i).minimalPrimes)
          (himage : ∀ i, Subtype.val '' E i = PrimeSpectrum.zeroLocus ((p i).asIdeal : Set (A i)))
          (g : ∀ i, R i) (u v : ∀ i, (R i)ˣ)
          (hg : ∀ i, g i = (u i : R i) * ((X i).presheaf.germ (U i) (x i).val (x i).property).hom (a i))
          (hl : ∀ i : ↥C, l i.val = (Ring.ord (R i) (g i)).toNat),
          (∀ i, j i (x i).val = η) ∧
          (∀ i, Ideal.span ({g i} : Set (R i)) ≠ ⊤ ∧
            Module.length (R i) (R i ⧸ Ideal.span ({g i} : Set (R i))) ≠ ⊤) ∧
          total = (∑ i : ↥C, n i.val * (Ring.ord (R i) (g i)).toNat) ∧
          total = (∑ i : ↥C, n i.val * (Ring.ord (R i) ((v i : R i) * g i)).toNat) ∧
          (0 < total ↔ ∃ i ∈ P, η ∈ V i) := by
  intro ι Y _ _ η D H hη hcut P V _ hclosed n l total hstep hn hoff C
  intro X j hj U hu x hx A R p _ _ a ha I E hE hp himage g u v hg hl
  choose e he using fun i : ↥C => n9AffineStalkGerm (hu i) (x i)
  have hcoord : ∀ i, g i = (u i : R i) * e i
      (algebraMap (A i) (Localization.AtPrime (p i).asIdeal) (a i)) := by
    intro i
    exact (hg i).trans (congrArg (fun z : R i => (u i : R i) * z) (he i (a i)).symm)
  have hs := fun i : ↥C => n9SpecifiedStalkInputs (a i) (ha i) (E i) (hE i)
    (p i) (hp i) (himage i) (e i) (g i) (u i) (hcoord i)
  have ht : ∀ i, Ring.ord (Localization.AtPrime (p i).asIdeal)
      (algebraMap (A i) (Localization.AtPrime (p i).asIdeal) (a i)) = Ring.ord (R i) (g i) :=
    fun i => n9StalkLengthTransport (e i) _ (g i) (u i) (hcoord i)
  have hloc : ∀ i, let O := Localization.AtPrime (p i).asIdeal
                   let L := Ring.ord O (algebraMap (A i) O (a i))
                   L ≠ ⊤ ∧ 0 < L.toNat := by
    intro i O L
    have hpos : 0 < Ring.ord (R i) (g i) :=
      Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr (hs i).1)
    have heq : L = Ring.ord (R i) (g i) := ht i
    rw [heq]
    exact ⟨(hs i).2, ENat.toNat_pos (ne_of_gt hpos) (hs i).2⟩
  let chart := fun (i : ↥C) (q : PrimeSpectrum (A i)) => j i ((hu i).fromSpec q)
  have hc : ∀ i, chart i (p i) = j i (x i).val :=
    fun i => congrArg (j i) ((hu i).fromSpec_primeIdealOf (x i))
  have hchart : ∀ i, closure ({chart i (p i)} : Set Y) = D := by
    intro i
    rw [hc i]
    exact hx i
  have hcommon := n9CommonGenericCoefficient η D hη P (fun i => η ∈ V i)
    n l total hstep hn hoff A p chart hchart a R e g u hcoord hl hloc ht
  have hC : ∀ i, i ∈ C ↔ i ∈ P ∧ η ∈ V i := fun _ => Finset.mem_filter
  have hB : ∀ i : ↥C, i ∈ C.attach ↔ D ⊆ V i.val ∩ H := by
    intro i
    refine ⟨fun _ => Set.subset_inter ?_ hcut, fun _ => Finset.mem_attach _ _⟩
    obtain ⟨hi, hv⟩ := (hC i.val).mp i.property
    rw [← hη]
    exact closure_minimal (Set.singleton_subset_iff.mpr hv) (hclosed i.val hi)
  have hsum := n9SamePointParentSum η D H hη hcut P C V hC hclosed C.attach hB
    R g v n l hn (fun i hi hnot => hoff i hi (fun hv => hnot ((hC i).mpr ⟨hi,hv⟩)))
    hl (fun i _ => (hs i).1) (fun i _ => (hs i).2)
  refine ⟨fun i => (hc i).symm.trans (hcommon.1 i), hs, hcommon.2.1, ?_, ?_⟩
  · exact hstep.trans hsum.2.1
  · rw [hstep]
    exact hsum.2.2

end Q484.Local
