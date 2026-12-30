import Q484.Local.PlaceIndex
import Q484.MixedFull.GridSectionJets
import Q484.MixedFull.CenterCharacter

namespace Q484.Mixed
set_option maxHeartbeats 4000000

theorem u8ReceivingOffsetExtension :
open CategoryTheory AlgebraicGeometry NumberField Finset IsDedekindDomain Q484.General Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Mixed in
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing in
∀ {K F L T I : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    {N : ℕ} [NeZero N] (place : Ideal (𝓞 K)) [place.IsMaximal]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (label : (I → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (z : vectorPoints E T L)
    (offset : ↥(primesOverFinset place (𝓞 F)) → I → ZMod N) (ww : T → L)
    (_ : ∀ u (j : ℕ) a, receivingVector E T (σ u) (j • Q + label a) =
      j • z + receivingVector E T (σ u) (label (a + j • offset u)))
    (_ : ∀ (j : Fin N) i, ((j.val • z).2.toMul i : L) = NormedSpace.exp (((j.val : L) / N) * ww i)),
    ∃ b : FinitePlace F → I → ZMod N,
      (∀ w : ↥(receivingPlaces F place), b w.val = offset ((receivingIndex F place).symm w)) ∧
      (∀ w, w ∉ receivingPlaces F place → b w = 0) ∧
      ∀ w : ↥(receivingPlaces F place),
        let τ := σ ((receivingIndex F place).symm w)
        (∀ (j : ℕ) a, receivingVector E T τ (j • Q + label a) =
          j • z + receivingVector E T τ (label (a + j • b w.val))) ∧
        (∀ (x : FullGrid I N) a, receivingVector E T τ (gridBlock Q label x a) =
          mixedRowIndex x a • z + receivingVector E T τ (gridBlock 0 label (markAddEquiv (b w.val) x) a)) ∧
        ∀ (y : FullGrid I N) (i : T), τ.toRingHom (((y.1.val • Q + label y.2.1).2.toMul i) : F) =
          NormedSpace.exp ((((markAddEquiv (b w.val) y).1.val : L) / N) * ww i) *
            τ.toRingHom ((label (markAddEquiv (b w.val) y).2.1).2.toMul i : F) := by
  classical
  intro K F L T I _ _ _ _ _ _ _ A E N _ place _ σ label Q z offset ww shift hexp
  let b : NumberField.FinitePlace F → I → ZMod N := fun w =>
    if h : w ∈ Q484.Local.receivingPlaces F place then
      offset ((Q484.Local.receivingIndex F place).symm ⟨w,h⟩) else 0
  have hb (w : ↥(Q484.Local.receivingPlaces F place)) :
      b w.val = offset ((Q484.Local.receivingIndex F place).symm w) := by
    dsimp only [b]
    rw [dif_pos w.property]
  refine ⟨b,hb,?_,?_⟩
  · intro w hw
    exact dif_neg hw
  · intro w
    dsimp only
    rw [hb w]
    let u := (Q484.Local.receivingIndex F place).symm w
    exact ⟨shift u,mixed_grid_shift E (σ u) label Q z (offset u) (shift u),
      centerCharacter (σ u) label Q z (offset u) ww (shift u) hexp⟩
end Q484.Mixed
