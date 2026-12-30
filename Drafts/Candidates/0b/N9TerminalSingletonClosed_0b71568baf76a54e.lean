import Mathlib

open AlgebraicGeometry Topology
open AlgebraicGeometry.Scheme.IdealSheafData

theorem Q484.Local.n9TerminalSingletonClosed : ∀ {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (Z : Set X) (hz : IsClosed Z) (hd : topologicalKrullDim Z ≤ 0),
    ∀ p ∈ Z, IsClosed ({p} : Set X) := by
  intro X hX Z hz hd p hp
  let I := vanishingIdeal (X := X) ⟨Z, hz⟩
  have hr : Set.range I.subschemeι = Z := I.range_subschemeι
  let e : I.subscheme ≃ₜ Z :=
    I.subschemeι.isEmbedding.toHomeomorph.trans (.setCongr hr)
  have hdim : topologicalKrullDim I.subscheme ≤ 0 :=
    (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).le.trans hd
  haveI : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  haveI : IsLocallyArtinian I.subscheme :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  have hmem : p ∈ Set.range I.subschemeι := hr.symm ▸ hp
  obtain ⟨x, rfl⟩ := hmem
  have hc := I.subschemeι.isClosedEmbedding.isClosedMap
    ({x} : Set I.subscheme) isClosed_singleton
  simpa only [Set.image_singleton] using hc
