import Q484.Local.DiscReceivingRows
import Q484.Local.PlaceSelection
import Q484.PositiveSection.ZeroArch
namespace Q484.Local
open Q484.Readout Q484.Main Finset
open scoped Classical Fin.CommRing
open scoped Fin.CommRing
theorem u8SameSampleDiscTests :
open Q484.Local Q484.Readout Q484.Main Finset in open scoped Classical Fin.CommRing in
∀ {I V W : Type} [Fintype I] {n N : ℕ} [NeZero N]
    (f : I → Option (Fin n) → Fin n → ZMod N)
    (S : Finset (FullGrid (Fin n) N))
    (hS : S = univ.image (fun i => gridTorsionEmbed (Fin n) N (f i)))
    (b : V → Fin n → ZMod N)
    (accept : V → FullGrid (Fin n) N → Prop)
    (arch : W → FullGrid (Fin n) N → Prop) (c : ℕ)
    (ha : ∀ v x, (S.filter fun y => ¬ accept v (x+y)).card ≤ c)
    (hw : ∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c),
    let marked := fun v x => accept v (discShear (b v) x)
    let zero := fun w (x : FullGrid (Fin n) N) => arch w (0,x.2)
    (∀ v x, (S.filter fun y => ¬ marked v (x+y)) =
      (S.filter fun y => ¬ accept v (discShear (b v) x + y))) ∧
    (∀ w x, (S.filter fun y => ¬ zero w (x+y)) =
      (S.filter fun y => ¬ arch w ((0,x.2) + y))) ∧
    (∀ v x, (S.filter fun y => ¬ marked v (x+y)).card ≤ c) ∧
    (∀ w x, (S.filter fun y => ¬ zero w (x+y)).card ≤ c) := by
  intro I V W _ n N _ f S hS b accept arch c ha hw marked zero
  have hm (v : V) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ marked v (x+y)) =
        (S.filter fun y => ¬ accept v (discShear (b v) x + y)) := by
    apply Finset.filter_congr
    intro y hy
    rw [hS] at hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have he : discShear (b v) (x + gridTorsionEmbed (Fin n) N (f i)) =
        discShear (b v) x + gridTorsionEmbed (Fin n) N (f i) := by
      apply (discShear (b v)).symm.injective
      rw [Equiv.symm_apply_apply, discShear_translate, Equiv.symm_apply_apply]
    simp only [marked, he]
  have hz (w : W) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ zero w (x+y)) =
        (S.filter fun y => ¬ arch w ((0,x.2) + y)) := by
    apply Finset.filter_congr
    intro y hy
    rw [hS] at hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have he : (0,x.2) + gridTorsionEmbed (Fin n) N (f i) =
        (0,(x + gridTorsionEmbed (Fin n) N (f i)).2) := by
      apply Prod.ext
      · change (0 : Fin N) + 0 = 0
        exact zero_add _
      · rfl
    simp only [zero, he]
  refine ⟨hm, hz, ?_, ?_⟩
  · intro v x
    rw [hm v x]
    exact ha v _
  · intro w x
    rw [hz w x]
    exact hw w _
end Q484.Local
