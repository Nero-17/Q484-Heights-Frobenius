import Q484RecoveryCorrected
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery093OneChoice {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    ∀ (b : Bool) (choice : ∀ j : Fin p.length, Option (↥(terms (p.get j)))),
      u.C * (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (u.R * correction b (p.get j) * u.C)
            (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod))).prod * u.R =
        (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (correction b (p.get j))
            (fun l => (((word (p.get j) l.val).map (encode b)).map u.data.1).prod))).prod := by
  letI := u.finΛ
  letI := u.decΛ
  intro T b choice
  let physical := fun j : Fin p.length =>
    (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
    (choice j).elim (correction b (p.get j))
      (fun l => (((word (p.get j) l.val).map (encode b)).map u.data.1).prod)
  have station (j : Fin p.length) :
      (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
        (choice j).elim (u.R * correction b (p.get j) * u.C)
          (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod) =
      u.R * physical j * u.C := by
    dsimp only [physical, T]
    cases choice j with
    | none => simp
    | some l =>
      simp only [Option.elim_some, Matrix.mul_smul, Matrix.smul_mul,
        pathTransport1720 u ((word (p.get j) l.val).map (encode b))]
  simp_rw [station]
  have h := recovery093Corrected u (fun _ : Fin p.length => (∅ : Finset Unit))
    (fun _ _ => []) (fun _ _ => 0) physical (List.ofFn (fun j : Fin p.length => j))
  simpa only [Finset.sum_empty, add_zero, List.map_ofFn, Function.comp_def] using h
end Q484.Compression.BoxInputs
