import Mathlib

open CategoryTheory AlgebraicGeometry

theorem Q484.Local.n9AffineSliceZeroLocus : ∀ {X : AlgebraicGeometry.Scheme.{0}} {V : X.Opens}
    (hV : AlgebraicGeometry.IsAffineOpen V)
    (a : X.presheaf.obj (Opposite.op V)) (T : Set ↥V)
    (hT : ∀ x : ↥V, x ∈ T ↔ X.evaluation V x.val x.property a = 0),
    let p : ↥V → PrimeSpectrum (X.presheaf.obj (Opposite.op V)) := hV.primeIdealOf
    let Z := PrimeSpectrum.zeroLocus
      (↑(Ideal.span ({a} : Set (X.presheaf.obj (Opposite.op V)))) :
        Set (X.presheaf.obj (Opposite.op V)))
    p ⁻¹' Z = T ∧ p '' T = Z ∧ Set.BijOn p T Z := by
  classical
  intro X V hV a T hT p Z
  have hm : ∀ x : ↥V, p x ∈ Z ↔ x ∈ T := by
    intro x
    rw [hT x, AlgebraicGeometry.Scheme.evaluation_eq_zero_iff_notMem_basicOpen,
      hV.mem_basicOpen_iff_notMem_primeIdealOf x a, not_not]
    change Ideal.span ({a} : Set (X.presheaf.obj (Opposite.op V))) ≤
      (hV.primeIdealOf x).asIdeal ↔ a ∈ (hV.primeIdealOf x).asIdeal
    rw [Ideal.span_le]
    exact Set.singleton_subset_iff
  have hinj : Function.Injective p := by
    intro x y h
    apply Subtype.ext
    exact (hV.fromSpec_primeIdealOf x).symm.trans
      ((congrArg (fun z => hV.fromSpec z) h).trans (hV.fromSpec_primeIdealOf y))
  have hsur : Function.Surjective p := by
    intro z
    refine ⟨hV.isoSpec.inv z, ?_⟩
    change hV.isoSpec.hom (hV.isoSpec.inv z) = z
    exact congrArg (fun f : (Spec (X.presheaf.obj (Opposite.op V))) ⟶
      (Spec (X.presheaf.obj (Opposite.op V))) => f z) hV.isoSpec.inv_hom_id
  have hbij : Set.BijOn p T Z := by
    refine ⟨fun x hx => (hm x).mpr hx, hinj.injOn, ?_⟩
    intro z hz
    obtain ⟨x, rfl⟩ := hsur z
    exact ⟨x, (hm x).mp hz, rfl⟩
  exact ⟨Set.ext (fun x => hm x), hbij.image_eq, hbij⟩
