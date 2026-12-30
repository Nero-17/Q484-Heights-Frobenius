import Q484.Spectral.ATGTriangle25
import Q484.Spectral.FullDiagonal

namespace Q484.Spectral
open Q484.Tensor
open scoped Classical

theorem atlasATGPlacementIso : ∀ (T U : ImageTarget), T ∈ n6CompleteTargets → PositivePlacementData T → PositivePlacementData U → (∃ _m : MetricSpace U.Y, CompleteSpace U.Y ∧ ∀ a b, U.dist a b = dist a b) → ∀ e : T.Y → U.Y, (∀ (S : Type) [Fintype S] (q : S → T.Y) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 → U.cost S (e ∘ q) D V = T.cost S q D V) → (∀ a b, U.dist (e a) (e b) = T.dist a b) ∧ ∃ j : T.Y ↪ U.Y, ⇑j = e := by
  intro T U ht t u hu e preserves
  have iso : ∀ a b, U.dist (e a) (e b) = T.dist a b := by
    intro a b
    let x : Fin 2 → T.Y := ![a,b]
    have price := preserves (Fin 2) x (fun i => i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2)
      _ (fullDiagonal_ne_zero (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2))
    exact (u.wire (e ∘ x) 0 1 (by decide)).symm.trans
      (price.trans (t.wire x 0 1 (by decide)))
  obtain ⟨mt, _, _, dt⟩ := ht.2
  obtain ⟨mu, _, du⟩ := hu
  letI : MetricSpace T.Y := mt
  letI : MetricSpace U.Y := mu
  have inj : Function.Injective e := by
    intro a b hab
    apply dist_eq_zero.mp
    rw [← dt, ← iso, hab, du, dist_self]
  exact ⟨iso, ⟨e, inj⟩, rfl⟩

end Q484.Spectral
