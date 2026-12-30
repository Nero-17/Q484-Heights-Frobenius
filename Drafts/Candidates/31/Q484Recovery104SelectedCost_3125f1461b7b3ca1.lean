import Q484Recovery104SelectedPath
import EarlyN5CanonicalBox117

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104SelectedCost {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    {s : ℕ} (n : ℕ) (d : Fin s → ℕ → Fin k → ℤ)
    (encode : Fin s → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Bool ⊕ (Register × Shift))
    (code : Bool → (Bool ⊕ (Register × Shift)) → Ξ)
    (weight : Fin s → ℕ → ℂ) (correction : Bool → Fin s → Matrix X X ℂ)
    (loss : Fin s → ℕ)
    (hl : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d i a)).map (encode i),
        (u.data.1 (code false j) - u.data.1 (code true j)).rank ≤ loss i)
    {Y Z : Type} [Fintype Y] [Fintype Z] (outMap : Matrix Y X ℂ) (inMap : Matrix X Z ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let p := List.ofFn (fun j : Fin s => j.rev)
    let word := fun i a => (Q484.Smooth.digitLetters m (d i a)).map (encode i)
    let T := fun j => u.R * u.data.1 j * u.C
    ∀ choice : Fin p.length → Option (↥(Finset.range (2*n+1))),
      let carried := fun b => (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
        (choice j).elim (u.R * correction b (p.get j) * u.C)
          (fun l => (((word (p.get j) l.val).map (code b)).map T).prod))).prod
      let cost := fun j : Fin p.length =>
        (choice j).elim (correction false (p.get j) - correction true (p.get j)).rank
          (fun l => (word (p.get j) l.val).length * loss (p.get j))
      (outMap * (u.C * carried false * u.R) * inMap -
       outMap * (u.C * carried true * u.R) * inMap).rank ≤ (List.ofFn cost).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro p word T choice carried cost
  let act := fun A : Matrix X X ℂ => Matrix.toLin basis basis (u.R * A * u.C)
  let c := fun b j => act (u.data.1 (code b (.inl j)))
  let shift := fun b r z => act (u.data.1 (code b (.inr (r,z))))
  let letter := fun b => Sum.elim (c b) (fun t : Register × Shift => shift b t.1 t.2)
  obtain ⟨hc,hr⟩ := earlyN5CanonicalBox117 u box basis code
  have h := recovery104SelectedPath u box basis c shift (fun _ : Fin s => Finset.range (2*n+1))
    word code weight correction p outMap inMap hc choice
  let charge := fun j => Module.finrank ℂ (LinearMap.range (letter false j - letter true j))
  have one (i : Fin s) (v : List (Bool ⊕ (Register × Shift)))
      (hv : ∀ j ∈ v, (u.data.1 (code false j) - u.data.1 (code true j)).rank ≤ loss i) :
      (v.map charge).sum ≤ v.length * loss i := by
    induction v with
    | nil => simp
    | cons j v ih =>
      have hj : charge j ≤ loss i := by
        have hj' := (hr (u.data.1 (code false j)) (u.data.1 (code true j))).trans_le
          (hv j (List.mem_cons_self ..))
        cases j with
        | inl a => exact hj'
        | inr t => exact hj'
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (v.length * loss i)]
      exact Nat.add_le_add hj (ih (fun a ha => hv a (List.mem_cons_of_mem _ ha)))
  let raw := fun j : Fin p.length =>
    (choice j).elim (correction false (p.get j) - correction true (p.get j)).rank
      (fun l => ((word (p.get j) l.val).map charge).sum)
  have step (j : Fin p.length) : raw j ≤ cost j := by
    dsimp only [raw, cost]
    cases choice j with
    | none => exact le_rfl
    | some l => exact one (p.get j) (word (p.get j) l.val) (hl _ _ l.property)
  have allSteps (v : List (Fin p.length)) : (v.map raw).sum ≤ (v.map cost).sum := by
    induction v with
    | nil => exact le_rfl
    | cons j v ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (step j) ih
  have total := allSteps (List.ofFn (fun j : Fin p.length => j))
  simp only [List.map_ofFn, Function.comp_def] at total
  exact h.trans total

end Q484.Compression.BoxInputs
