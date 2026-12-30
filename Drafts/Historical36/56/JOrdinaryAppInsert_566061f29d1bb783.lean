import JActualAppNextTargets
import Q484.Spectral.PlacedPositive
namespace Q484.Spectral
open scoped Classical

theorem ordinaryInsertion (T : ImageTarget) (hn : T.ordinary) [Nonempty T.Y]
    {S I : Type} [Fintype S] [Fintype I] (x : S → T.Y) (e : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    T.cost S x (incidenceBasis e D) (incidenceTensor e D V) = T.cost I (x ∘ e) D V := by
  by_cases hv : V = 0
  · subst V
    change T.cost S x (incidenceBasis e D) 0 = _
    rw [hn.zero, hn.zero]
  have hw : incidenceTensor e D V ≠ 0 := by
    intro he
    apply hv
    funext y
    simpa [incidenceTensor] using congrFun he (incidenceEquiv e D y)
  rcases subsingleton_or_nontrivial S with hs | hs
  · have h : Nonempty T.Y := inferInstance
    obtain ⟨y⟩ := h
    cases isEmpty_or_nonempty S with
        obtain ⟨s⟩ := h
      rw [show x = fun _ => x s by funext i; rw [hs.elim i s]]
      exact (hn.collapse _ (x s) _ _ hw).trans (hn.collapse _ (x s) _ _ hv).symm
  · obtain ⟨Q,t,_,hvalue,hplaced⟩ := hn.normal S x
    rw [hvalue _ _ hw, hplaced I e D V hv]
    rfl

end Q484.Spectral
