import Q484.Smooth.FlattenDigits
import Q484.Smooth.Kernel

namespace Q484.Unnumbered20

theorem earlyN5GridPullback44 {L M : Type} [Semiring M] (m k b s l n : ℕ)
    (t : Fin l → Fin (b*s) × Bool)
    (d : Fin (b*s) × Bool → ℕ → Fin k → ℤ)
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (stations : Fin (b*s) × Bool → ℤ → List L) (leg : Fin l → ℤ → List L)
    (terms : Fin l → ℕ → List L → M) (correction : Fin l → M) :
    let r := fun i : Fin (b*s) × Bool => ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val
    let freq := fun i a => (2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a
    (∀ i, ∀ a ∈ Finset.range (2*n+1), stations i (freq i a) =
      (Q484.Smooth.digitLetters m (d i a)).map (encode i)) →
    (∀ j, ∀ a ∈ Finset.range (2*n+1), leg j (freq (t j) a) =
      (Q484.Smooth.digitLetters m (d (t j) a)).map (encode (t j))) →
    let stationSum := fun (w : Fin l → ℤ → List L) (j : Fin l) =>
      correction j + ∑ a ∈ Finset.range (2*n+1), terms j a (w j (freq (t j) a))
    (∀ j, ∀ a ∈ Finset.range (2*n+1), leg j (freq (t j) a) = stations (t j) (freq (t j) a)) ∧
    stationSum leg = stationSum (fun j => stations (t j)) ∧
    ∀ p : List (Fin l), (p.map (stationSum leg)).prod =
      (p.map (stationSum (fun j => stations (t j)))).prod := by
  intro r freq hs hl stationSum
  have eq (j : Fin l) (a : ℕ) (ha : a ∈ Finset.range (2*n+1)) :
      leg j (freq (t j) a) = stations (t j) (freq (t j) a) :=
    (hl j a ha).trans (hs (t j) a ha).symm
  have sums : stationSum leg = stationSum (fun j => stations (t j)) := by
    funext j
    unfold stationSum
    apply congrArg (fun y : M => correction j + y)
    apply Finset.sum_congr rfl
    intro a ha
    exact congrArg (terms j a) (eq j a ha)
  refine ⟨eq, sums, ?_⟩
  intro p
  rw [sums]

end Q484.Unnumbered20
