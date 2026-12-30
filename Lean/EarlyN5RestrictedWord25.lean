import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5RestrictedWord25 {E X Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Submodule ℂ E)
    (letters : X → E →L[ℂ] E) (stable : ∀ i, ∀ x ∈ S, letters i x ∈ S)
    (readout : E → Y) (correction : E →L[ℂ] E)
    (fixed : ∀ x ∈ S, correction x ∈ S) :
    let restricted := fun i => (letters i).restrict (stable i)
    (∀ (w : List X) (x : S),
      (((w.map restricted).prod x : S) : E) = (w.map letters).prod (x : E)) ∧
    (∀ (w : List X) (x : S),
      (readout ∘ (fun z : S => (z : E))) ((w.map restricted).prod x) =
        readout ((w.map letters).prod (x : E))) ∧
    (∀ (u v : List X) (x : S),
      ((((u.map restricted).prod * correction.restrict fixed * (v.map restricted).prod) x : S) : E) =
        ((u.map letters).prod * correction * (v.map letters).prod) (x : E)) := by
  intro restricted
  have action : ∀ (w : List X) (x : S),
      (((w.map restricted).prod x : S) : E) = (w.map letters).prod (x : E) := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons i w ih =>
      intro x
      change letters i (((w.map restricted).prod x : S) : E) =
        letters i ((w.map letters).prod (x : E))
      exact congrArg (letters i) (ih x)
  refine ⟨action, fun w x => congrArg readout (action w x), ?_⟩
  intro u v x
  change (((u.map restricted).prod ((correction.restrict fixed) ((v.map restricted).prod x)) : S) : E) =
    (u.map letters).prod (correction ((v.map letters).prod (x : E)))
  rw [action, ContinuousLinearMap.coe_restrict_apply, action]

end Q484.Unnumbered20
