import Q484Recovery046
import JActualHeightFiniteTranslate
namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing
set_option maxHeartbeats 4800000

theorem recovery052 {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (x : I → D.toAffine.Point) :
    let good := fun z : D.toAffine.Point => z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
      eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
      ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
        IsUnit (eval t (U (true,j)))
    ∃ y w : D.toAffine.Point, good y ∧ good w ∧ (∀ i, good (x i + w)) ∧
      (∀ z, good (z+y) ∨ good (z+w)) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ := by
  intro good
  have unit (z : D.toAffine.Point) (j : Bool)
      (ne : eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0)
      (t : Bool → R) (ht : affineCoords D.toAffine z = residue R ∘ t) :
      IsUnit (eval t (U (true,j))) := by
    rw [ht] at ne
    have natural (P : MvPolynomial Bool R) :
        eval (residue R ∘ t) (MvPolynomial.map (residue R) P) = residue R (eval t P) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q hp hq => simp only [map_add, hp, hq]
      | mul_X P i hp => simp [hp, Function.comp_apply]
    rw [natural] at ne
    exact (residue_ne_zero_iff_isUnit _).mp ne
  obtain ⟨y,hy⟩ := actualTranslatedCover (residue R) D U b gb 0
  obtain ⟨ny,by',dy⟩ := hy y (by simp)
  have gy : good y := ⟨ny,by',fun j => ⟨(dy j).1, unit y j (dy j).1⟩⟩
  have hg : ∀ᶠ z in cofinite, good z := by
    unfold represents at gb
    filter_upwards [gb] with z hz
    exact ⟨hz.1,hz.2.2.1,fun j => ⟨hz.2.1 j, unit z j (hz.2.1 j)⟩⟩
  let bad := {z : D.toAffine.Point | ¬ good (z+y)}
  have hb : bad.Finite := by
    have fin : Set.Finite {z : D.toAffine.Point | ¬ good z} := hg
    exact fin.preimage ((show Set.InjOn (fun z => z+y) Set.univ from
      fun _ _ _ _ he => add_right_cancel he).mono (Set.subset_univ _))
  letI := hb.fintype
  let marks : I ⊕ ↥bad → D.toAffine.Point := Sum.elim x Subtype.val
  obtain ⟨w,hw⟩ := actualFiniteTranslate D U b gb marks
  have allMarks (i) : good (marks i + w) :=
    hw _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  refine ⟨y,w,gy,hw _ (Set.mem_insert _ _),fun i => allMarks (.inl i),?_,recovery046Cover D.toAffine⟩
  intro z
  by_cases h : good (z+y)
  · exact Or.inl h
  · exact Or.inr (allMarks (.inr ⟨z,h⟩))

#print axioms recovery052
end Q484.CrystalFull
