import Q484.MixedSlots.Stopping
import Q484.NodeVary.Stopping

open scoped Classical
open Q484.Stopping

theorem Q484.MixedSlots.u10PureSlotStopped :
    ∀ {κ θ : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    (T : Matrix κ κ (MvPolynomial θ ℚ)) (w : κ → ℂ)
    (k p n D m : ℕ) (F : Set ((Fin k → κ) → ℤ)),
    Q484.NodeVary.StoppedAt T w k p n D m F ↔
      Q484.MixedSlots.SlotStoppedAt k T (fun x => ∏ i, w (x i)) p n D m
        (Q484.Stopping.symmetryForms κ k) F := by
  intro κ θ _ _ _ _ T w k p n D m F
  constructor
  · rintro ⟨hn, hm, hp, hd, hsym, hact, hsample⟩
    refine ⟨hn, hm, hp, hd, ?_, hact, hsample⟩
    intro K inst v hv
    apply (equationSpace_iff _ _ _).mpr
    rintro f ⟨x, σ, rfl⟩
    rw [equality_form, sub_eq_zero]
    exact hsym K v hv x σ
  · rintro ⟨hn, hm, hp, hd, hinit, hact, hsample⟩
    refine ⟨hn, hm, hp, hd, ?_, hact, hsample⟩
    intro K inst v hv x σ
    have he := (equationSpace_iff _ _ _).mp (hinit K hv)
      (Pi.single x 1 - Pi.single (x ∘ σ) 1) ⟨x, σ, rfl⟩
    rwa [equality_form, sub_eq_zero] at he
