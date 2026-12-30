import Q484RecoveryCorrected
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem recovery093ChoiceBridge {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
      ((p.map (fun i => u.R * correction b i * u.C +
        ∑ l ∈ terms i, weight i l • (((word i l).map (encode b)).map T).prod)).prod =
      ∑ choice : ∀ j : Fin p.length, Option (↥(terms (p.get j))),
        (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (u.R * correction b (p.get j) * u.C)
            (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod))).prod) →
      ((p.map (fun i => correction b i +
        ∑ l ∈ terms i, weight i l • (((word i l).map (encode b)).map u.data.1).prod)).prod =
      ∑ choice : ∀ j : Fin p.length, Option (↥(terms (p.get j))),
        (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (correction b (p.get j))
            (fun l => (((word (p.get j) l.val).map (encode b)).map u.data.1).prod))).prod) →
      u.C * (∑ choice : ∀ j : Fin p.length, Option (↥(terms (p.get j))),
        (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (u.R * correction b (p.get j) * u.C)
            (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod))).prod) * u.R =
      ∑ choice : ∀ j : Fin p.length, Option (↥(terms (p.get j))),
        (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (correction b (p.get j))
            (fun l => (((word (p.get j) l.val).map (encode b)).map u.data.1).prod))).prod := by
  letI := u.finΛ
  letI := u.decΛ
  intro T b hCarried hPhysical
  rw [← hCarried, ← hPhysical]
  exact recovery093Corrected u terms (fun i l => (word i l).map (encode b))
    weight (correction b) p
end Q484.Compression.BoxInputs
