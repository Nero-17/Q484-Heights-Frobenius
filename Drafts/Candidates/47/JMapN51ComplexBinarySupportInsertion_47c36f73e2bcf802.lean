import Q484.Spectral.ImageTarget
import Q484.Perimeter.Scalar

namespace Q484.Spectral
open scoped Classical


theorem n51ComplexBinarySupportInsertion :
    ∀ (T : Q484.Spectral.ImageTarget) (_ : T.ordinary)
      (S : Type) [Fintype S] (x : S → T.Y) (I : Set S) (_ : I.Nonempty),
    T.cost S x (fun i => i ∈ I → Fin 2)
      (Q484.Perimeter.Scalar.fullDiagonal (𝕜 := ℂ) I (Fin 2)) =
    T.cost I (fun i : I => x i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
      (Q484.Perimeter.Scalar.fullDiagonal (𝕜 := ℂ) Set.univ (Fin 2)) := by
  intro T h S _ x I hI
  have nz : ∀ (J : Type) (A : Set J),
      Q484.Perimeter.Scalar.fullDiagonal (𝕜 := ℂ) A (Fin 2) ≠ 0 := by
    intro J A hz
    have eq := congrFun hz (fun _ _ => (0 : Fin 2))
    simp only [Q484.Perimeter.Scalar.fullDiagonal, Pi.zero_apply,
      if_pos (show ∃ a : Fin 2, ∀ (i : J) (_ : i ∈ A), (0 : Fin 2) = a from
        ⟨0, fun _ _ => rfl⟩)] at eq
    exact one_ne_zero eq
  rcases subsingleton_or_nontrivial S with hs | hn
  · obtain ⟨a, _⟩ := hI
    have hx : x = fun _ => x a := funext fun i => congrArg x (hs.elim i a)
    rw [hx]
    exact (h.collapse S (x a) _ _ (nz S I)).trans
      (h.collapse I (x a) _ _ (nz I Set.univ)).symm
  · let _ : Nontrivial S := hn
    let e : I → S := Subtype.val
    let D : I → Type := fun i => i ∈ (Set.univ : Set I) → Fin 2
    let f : ∀ s : S, (s ∈ I → Fin 2) ≃ incidenceBasis e D s :=
      fun s => {
        toFun := fun u j _ => u ((show j.val.val = s from j.property) ▸ j.val.property)
        invFun := fun z hs => z ⟨⟨s, hs⟩, rfl⟩ (Set.mem_univ _)
        left_inv := by intro u; funext hs; rfl
        right_inv := by
          intro z
          funext j hj
          rcases j with ⟨⟨a, ha⟩, he⟩
          change a = s at he
          subst a
          rfl }
    let V : (∀ i, D i) → ℂ := Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2)
    have diag : Q484.Perimeter.Scalar.fullDiagonal (𝕜 := ℂ) I (Fin 2) =
        fun u => incidenceTensor e D V (fun s => f s (u s)) := by
      funext u
      have hiff : (∃ a : Fin 2, ∀ i (hi : i ∈ I), u i hi = a) ↔
          (∃ a : Fin 2, ∀ i : I, ∀ _ : i ∈ (Set.univ : Set I), u i.val i.property = a) := by
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨a, fun i _ => ha i.val i.property⟩
        · rintro ⟨a, ha⟩
          exact ⟨a, fun i hi => ha ⟨i, hi⟩ (Set.mem_univ _)⟩
      unfold incidenceTensor V Q484.Perimeter.Scalar.fullDiagonal
      split_ifs <;> first
        | rfl
        | exact absurd (hiff.mp (by assumption)) (by assumption)
        | exact absurd (hiff.mpr (by assumption)) (by assumption)
    obtain ⟨Q, t, _, whole, part⟩ := h.normal S x
    refine (whole _ _ (nz S I)).trans (Eq.trans ?_ (part I e D V (nz I Set.univ)).symm)
    apply congrArg (fun v : ℝ => t * (Real.log v / Real.log 2))
    rw [diag]
    unfold OrdinarySystem.placed
    convert Q.relabel (D := fun s => s ∈ I → Fin 2) (E := incidenceBasis e D) f
      (incidenceTensor e D V) using 1 <;>
      first | rfl | exact Subsingleton.elim _ _ | (congr 1 <;> exact Subsingleton.elim _ _)

end Q484.Spectral
