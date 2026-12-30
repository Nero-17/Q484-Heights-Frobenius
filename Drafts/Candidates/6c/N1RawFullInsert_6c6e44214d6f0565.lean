import Q484.Perimeter.FlatLaw
import Q484.Perimeter.Scalar
import Q484.Spectral.SubsetDiagonal

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

theorem n1RawFullInsert : open scoped Classical in
∀ (raw : Q484.Tensor.ProbeGlobalCost), (Q484.Tensor.probeEuclideanTarget raw).ordinary →
  (∀ (S : Type) [Fintype S] [Nonempty S] (p : S → ℂ), Function.Injective p →
    raw S (fun i => ((p i).re, (p i).im)) (fun i => i ∈ (Set.univ : Set S) → Fin 2)
      (Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2)) =
        Q484.Tensor.δ ((fun z : ℂ => (z.re, z.im)) '' Set.range p)) ∧
  (∀ (S : Type) [Fintype S] (p : S → ℂ), Function.Injective p →
    ∀ I : Set S, I.Nonempty →
    raw S (fun i => ((p i).re, (p i).im)) (fun i => i ∈ I → Fin 2)
      (Q484.Perimeter.Scalar.fullDiagonal I (Fin 2)) =
    raw ↥I (fun i : ↥I => ((p i.val).re, (p i.val).im))
      (fun i => i ∈ (Set.univ : Set ↥I) → Fin 2)
      (Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2))) := by
  intro raw hr
  let F : FlatCost δ := {
    cost := raw
    normal := (probeFlatCost ordinary_flat_law raw hr).normal
    binary := ordinary_flat_law raw hr
    singleton := (probeFlatCost ordinary_flat_law raw hr).singleton }
  have inj : Function.Injective (fun z : ℂ => (z.re, z.im)) := by
    intro z w h
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  constructor
  · intro S _ _ p hp
    let x := fun i => ((p i).re, (p i).im)
    have hx : Function.Injective x := inj.comp hp
    have eq : Set.range x = (fun z : ℂ => (z.re,z.im)) '' Set.range p := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨p i,⟨i,rfl⟩,rfl⟩
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
    have h := F.globalDiagonal x hx (Fin 2)
    rw [Fintype.card_fin,Nat.cast_ofNat,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
      mul_one,eq] at h
    exact h
  · intro S _ p hp I hI
    let x := fun i => ((p i).re, (p i).im)
    have hx : Function.Injective x := inj.comp hp
    letI : Nonempty ↥I := hI.to_subtype
    change F.cost S x (fun i => i ∈ I → Fin 2) (fullDiagonal I (Fin 2)) =
      F.cost ↥I (fun i => x i.val) (fun i => i ∈ (Set.univ : Set ↥I) → Fin 2)
        (fullDiagonal Set.univ (Fin 2))
    rcases subsingleton_or_nontrivial S with h | h
    · letI := h
      rw [F.singleton S x _ _ (fullDiagonal_ne_zero _ _),
        F.singleton ↥I _ _ _ (fullDiagonal_ne_zero _ _)]
    · letI := h
      obtain ⟨Q,t,n⟩ := F.normal S x hx
      rw [n.value _ _ (fullDiagonal_ne_zero _ _),subsetDiagonal]
      exact (n.placed (fun i : ↥I => i.val) (fun i => i ∈ (Set.univ : Set ↥I) → Fin 2)
        (fullDiagonal Set.univ (Fin 2)) (fullDiagonal_ne_zero _ _)).symm

end
end Q484.Perimeter
