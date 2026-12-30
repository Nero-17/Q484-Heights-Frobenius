import Q484.Compression.StationError

namespace Q484.Compression

theorem recovery104ReverseError {X K : Type} [Fintype X] [DecidableEq X]
    [Field K] {s : ℕ} (station : Fin s → Fin s × Bool)
    (physical : Bool → Fin s × Bool → Matrix X X ℂ)
    (rounded : (K →+* ℂ) → Bool → Fin s → Matrix X X ℂ)
    (ι : K →+* ℂ) (charge : Fin s → Bool → X → X → ℝ)
    (actual : ∀ i b x y,
      ‖physical b (station i) x y - rounded ι b i x y‖ ≤ charge i b x y)
    (M δ : ℝ) (hM : 1 ≤ M) (hd : 0 ≤ δ)
    (hc : ∀ i b x y, charge i b x y ≤ δ)
    (hp : ∀ i b x y, ‖physical b (station i) x y‖ + δ ≤ M) :
    let path := List.ofFn (fun j : Fin s => station j.rev)
    let p := List.ofFn (fun j : Fin s => j.rev)
    let budget := (Fintype.card X : ℝ)^s * (s + 1 : ℕ) * M^s * δ
    (∀ b x y, ‖(path.map (physical b)).prod x y -
      (p.map (rounded ι b)).prod x y‖ ≤ budget) ∧
    ∀ x y, ‖((path.map (physical false)).prod - (path.map (physical true)).prod) x y -
      ((p.map (rounded ι false)).prod - (p.map (rounded ι true)).prod) x y‖ ≤ 2 * budget := by
  intro path p budget
  have side (b : Bool) (x y : X) :
      ‖(path.map (physical b)).prod x y - (p.map (rounded ι b)).prod x y‖ ≤ budget := by
    have approx (i : Fin s) (a c : X) :
        Q484.Smooth.entryApprox M δ (physical b (station i) a c) (rounded ι b i a c) := by
      have he := (actual i b a c).trans (hc i b a c)
      refine ⟨(le_add_of_nonneg_right hd).trans (hp i b a c), ?_, he⟩
      have rev : ‖rounded ι b i a c - physical b (station i) a c‖ ≤ δ := by
        rw [norm_sub_rev]
        exact he
      calc
        _ = ‖physical b (station i) a c +
            (rounded ι b i a c - physical b (station i) a c)‖ := by rw [add_comm, sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans ((add_le_add le_rfl rev).trans (hp i b a c))
    have ep : path = p.map station := by
      simp only [path, p, List.map_ofFn, Function.comp_def]
    rw [ep, List.map_map]
    simpa only [budget, p, List.length_ofFn] using
      rounded_word_error (physical b ∘ station) (rounded ι b) M δ hM hd approx p x y
  refine ⟨side, ?_⟩
  intro x y
  rw [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (side false x y) (side true x y))

end Q484.Compression
