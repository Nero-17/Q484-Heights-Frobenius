import Q484Recovery093StationCoords
import Q484Recovery093OneChoice
import Q484.Tensor.Rank

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104SelectedPath {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift I L : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (c : Bool → Bool → Module.End ℂ box)
    (s : Bool → Register → Shift → Module.End ℂ box)
    (terms : I → Finset L) (word : I → L → List (Bool ⊕ (Register × Shift)))
    (encode : Bool → (Bool ⊕ (Register × Shift)) → Ξ) (weight : I → L → ℂ)
    (correction : Bool → I → Matrix X X ℂ) (p : List I)
    {Y Z : Type} [Fintype Y] [Fintype Z] (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let letter := fun b => Sum.elim (c b) (fun t : Register × Shift => s b t.1 t.2)
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (encode b j) * u.C) →
    ∀ choice : ∀ j : Fin p.length, Option (↥(terms (p.get j))),
      let T := fun j => u.R * u.data.1 j * u.C
      let carried := fun b => (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
        (choice j).elim (u.R * correction b (p.get j) * u.C)
          (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod))).prod
      let cost := fun j : Fin p.length =>
        (choice j).elim (correction false (p.get j) - correction true (p.get j)).rank
          (fun l => ((word (p.get j) l.val).map (fun a => Module.finrank ℂ
            (LinearMap.range (letter false a - letter true a)))).sum)
      (outMap * (u.C * carried false * u.R) * inMap -
       outMap * (u.C * carried true * u.R) * inMap).rank ≤ (List.ofFn cost).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro letter hl choice T carried cost
  let physical := fun b (j : Fin p.length) =>
    (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
    (choice j).elim (correction b (p.get j))
      (fun l => (((word (p.get j) l.val).map (encode b)).map u.data.1).prod)
  have leg (b : Bool) : u.C * carried b * u.R = (List.ofFn (physical b)).prod :=
    recovery093OneChoice u terms word encode weight correction p b choice
  have step (j : Fin p.length) : (physical false j - physical true j).rank ≤ cost j := by
    dsimp only [physical, cost]
    cases choice j with
    | none => simp
    | some l =>
      have h := recovery093StationCoords u box basis c s ({()} : Finset Unit)
        (fun _ => weight (p.get j) l.val) (fun _ => word (p.get j) l.val)
        encode (fun _ => 0) (fun _ => 0) hl (by intro b; simp)
      have zeroRange : LinearMap.range ((0 : Module.End ℂ box) - 0) = ⊥ := by
        apply le_bot_iff.mp
        rintro _ ⟨x, rfl⟩
        simp
      rw [zeroRange, finrank_bot, zero_add] at h
      simpa [letter] using h
  have bound (v : List (Fin p.length)) :
      (v.map (fun j => (physical false j - physical true j).rank)).sum ≤
        (v.map cost).sum := by
    induction v with
    | nil => exact le_rfl
    | cons j v ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (step j) ih
  have telescope := Q484.Tensor.wordCorrectionRank
    (List.ofFn (fun j : Fin p.length => (physical false j, physical true j)))
  have total := bound (List.ofFn (fun j : Fin p.length => j))
  simp only [List.map_ofFn, Function.comp_def] at telescope total
  rw [leg false, leg true, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (telescope.trans total))

end Q484.Compression.BoxInputs
