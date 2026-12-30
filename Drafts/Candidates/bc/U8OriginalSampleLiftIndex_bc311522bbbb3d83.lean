import Q484.Division.ReceivingGrid
import Q484.General.MarkAutomorphism
import Q484.MixedFull.MixedHeightSample
import Q484.Scales.PaperDefs

open Finset Q484.Readout Q484.Division Q484.Mixed Q484.Scales
open scoped Classical Fin.CommRing
namespace Q484.Mixed
theorem u8OriginalSampleLiftIndex :
open Finset Q484.Readout Q484.Division Q484.Mixed Q484.Scales in
open scoped Classical Fin.CommRing in
∀ {n N m : ℕ} [NeZero N] {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    (T : Type) [Fintype T] [DecidableEq T]
    (t : P → Option (Fin n) → Fin n → ZMod N)
    (S : Finset (FullGrid (Fin n) N))
    (hinj : Function.Injective t)
    (himage : S = univ.image (fun i => gridTorsionEmbed (Fin n) N (t i)))
    (hne : S.Nonempty) (hcard : S.card = Fintype.card P)
    (hsize : Fintype.card P = ⌈smoothR m^31⌉₊^2),
    let lifted := S.map (mixedHeightLift T)
    let index := fun i => mixedHeightLift T (gridTorsionEmbed (Fin n) N (t i))
    lifted.Nonempty ∧ lifted.card = ⌈smoothR m^31⌉₊^2 ∧
    Function.Injective index ∧ (∀ y, y ∈ lifted ↔ ∃ i, index i = y) ∧
    (∀ (a : Option T) i, mixedHeightProj a (index i) = gridTorsionEmbed (Fin n) N (t i)) ∧
    (∀ y ∈ lifted, ∀ b : Fin n ⊕ T → ZMod N, Q484.General.markAddEquiv b y = y) := by
  intro n N m _ P _ _ _ T _ _ t S hinj himage hne hcard hsize lifted index
  have hmem (y : FullGrid (Fin n ⊕ T) N) : y ∈ lifted ↔ ∃ i, index i = y := by
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      rw [himage] at hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Finset.mem_map.mpr ⟨gridTorsionEmbed (Fin n) N (t i), ?_, rfl⟩
      rw [himage]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  refine ⟨hne.map, ?_, ?_, hmem, ?_, ?_⟩
  · dsimp only [lifted]
    rw [Finset.card_map, hcard, hsize]
  · intro i j hij
    exact hinj ((gridTorsionEmbed (Fin n) N).injective ((mixedHeightLift T).injective hij))
  · exact fun a i => mixedHeightProj_lift a (gridTorsionEmbed (Fin n) N (t i))
  · intro y hy b
    obtain ⟨i, rfl⟩ := (hmem y).mp hy
    rw [Q484.General.markAddEquiv_apply]
    have he : (index i).1 = 0 := rfl
    simp [he] <;> rfl
end Q484.Mixed
