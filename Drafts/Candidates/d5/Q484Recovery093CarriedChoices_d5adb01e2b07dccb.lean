import Q484Recovery093CarriedExpansion
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery093CarriedChoices {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {I L Letter : Type} (terms : I → Finset L) (word : I → L → List Letter)
    (encode : Bool → Letter → Ξ) (weight : I → L → ℂ)
    (correction : Bool → I → Matrix X X ℂ) (p : List I) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    ∀ b : Bool,
      (p.map (fun i => u.R * correction b i * u.C +
        ∑ l ∈ terms i, weight i l • (((word i l).map (encode b)).map T).prod)).prod =
      ∑ choice : ∀ j : Fin p.length, Option (↥(terms (p.get j))),
        (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (u.R * correction b (p.get j) * u.C)
            (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod))).prod := by
  letI := u.finΛ
  letI := u.decΛ
  intro T b
  let carried := fun i => u.R * correction b i * u.C +
    ∑ l ∈ terms i, weight i l • (((word i l).map (encode b)).map T).prod
  have station (j : Fin p.length) :
      carried (p.get j) = u.R * correction b (p.get j) * u.C +
        ∑ l : ↥(terms (p.get j)), weight (p.get j) l.val •
          (((word (p.get j) l.val).map (encode b)).map T).prod := by
    exact congrArg (fun a => u.R * correction b (p.get j) * u.C + a)
      (Finset.sum_coe_sort (terms (p.get j)) (fun l => weight (p.get j) l •
        (((word (p.get j) l).map (encode b)).map T).prod)).symm
  have ordered : p.map carried = List.ofFn (fun j => carried (p.get j)) :=
    (List.ofFn_getElem_eq_map p carried).symm
  refine Eq.trans (congrArg List.prod ordered) ?_
  simp_rw [station]
  refine Eq.trans (recovery093CarriedExpansion u
    (L := fun _ : Fin p.length => L) (fun j => terms (p.get j))
    (fun j l => (word (p.get j) l).map (encode b))
    (fun j => weight (p.get j)) (fun j => correction b (p.get j))) ?_
  apply Finset.sum_congr rfl
  intro choice _
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  cases choice j <;> simp
end Q484.Compression.BoxInputs
