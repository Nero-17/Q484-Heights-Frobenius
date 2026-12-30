import Q484.Corners.Cross
import Q484.Smooth.BlockFlatten
import Q484.Compression.LocalShift

namespace Q484.Compression

theorem earlyN5FrequencyTable55 {T Y W X Register Shift Ξ : Type}
    [DecidableEq T] [DecidableEq Y] [DecidableEq W] [Fintype W]
    {N k count : ℕ} [NeZero N]
    (origin : W → Fin k → ℤ)
    (e : (T × Y × W × (Fin k → Fin N)) ≃ X)
    (tag : Fin count → Register × Shift → Ξ)
    (decode : Ξ → Fin k → ℤ)
    (index : Fin count → Register × Shift → Fin k)
    (r : Fin count → Register × Shift → ℕ)
    (z : Fin count → Register × Shift → ℤ)
    (encoded : ∀ j a t, decode (tag j a) t =
      if t = index j a then (2 : ℤ) ^ r j a * z j a else 0) :
    let f := fun j a (t : Fin k) =>
      if t = index j a then (2 : ℤ) ^ r j a * z j a else 0
    let M := fun (b : Bool) (v : Fin k → ℤ) =>
      if b then Q484.Smooth.blockShiftLetter N W v
      else Q484.Corners.globalMatrix N origin (-v) 1
    ∀ j a i c, tag j a = tag i c →
      f j a = f i c ∧
      ∀ b, M b (f j a) = M b (f i c) ∧
        (Q484.Compression.registerShift T (Q484.Compression.registerShift Y (M b (f j a)))).reindex e e =
        (Q484.Compression.registerShift T (Q484.Compression.registerShift Y (M b (f i c)))).reindex e e := by
  intro f M j a i c he
  have same : f j a = f i c := by
    funext t
    exact (encoded j a t).symm.trans
      ((congrArg (fun l => decode l t) he).trans (encoded i c t))
  exact ⟨same, fun b => by rw [same]; exact ⟨rfl,rfl⟩⟩

end Q484.Compression
