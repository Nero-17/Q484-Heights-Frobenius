import Q484Recovery093ChoiceSum
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem choiceRankAdd {Y : Type} [Fintype Y] [DecidableEq Y]
    (A B : Matrix Y Y ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  let e := Pi.basisFun ℂ Y
  rw [Matrix.rank_eq_finrank_range_toLin (A + B) e e,
    Matrix.rank_eq_finrank_range_toLin A e e,
    Matrix.rank_eq_finrank_range_toLin B e e, map_add]
  have h : LinearMap.range (Matrix.toLin e e A + Matrix.toLin e e B) ≤
      LinearMap.range (Matrix.toLin e e A) ⊔ LinearMap.range (Matrix.toLin e e B) := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨Matrix.toLin e e A x, ⟨x,rfl⟩,
      Matrix.toLin e e B x, ⟨x,rfl⟩, rfl⟩
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (Matrix.toLin e e A)) (LinearMap.range (Matrix.toLin e e B))).le)

private theorem choiceRankSum {Y S : Type} [Fintype Y] [DecidableEq Y]
    (s : Finset S) (f : S → Matrix Y Y ℂ) :
    (∑ j ∈ s, f j).rank ≤ ∑ j ∈ s, (f j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (choiceRankAdd _ _).trans (Nat.add_le_add (le_refl _) ih)

theorem recovery101ChoiceRank {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    let physical := fun (b : Bool) (choice : ∀ j : Fin p.length, Option (↥(terms (p.get j)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
        (choice j).elim (correction b (p.get j))
          (fun l => (((word (p.get j) l.val).map (encode b)).map u.data.1).prod))).prod
    let carried := fun (b : Bool) (choice : ∀ j : Fin p.length, Option (↥(terms (p.get j)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
        (choice j).elim (u.R * correction b (p.get j) * u.C)
          (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod))).prod
    ((∑ j, physical false j) - ∑ j, physical true j).rank =
      ((∑ j, carried false j) - ∑ j, carried true j).rank ∧
    ((∑ j, physical false j) - ∑ j, physical true j).rank ≤
      ∑ j, (carried false j - carried true j).rank ∧
    ∀ j, (physical false j - physical true j).rank =
      (carried false j - carried true j).rank := by
  letI := u.finΛ
  letI := u.decΛ
  intro T physical carried
  have preserve {Y : Type} [Fintype Y] [DecidableEq Y]
      (C : Matrix X Y ℂ) (R : Matrix Y X ℂ) (rc : R * C = 1)
      (A B : Matrix Y Y ℂ) (P Q : Matrix X X ℂ)
      (hp : C * A * R = P) (hq : C * B * R = Q) :
      (P - Q).rank = (A - B).rank := by
    have h : C * (A - B) * R = P - Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hp, hq]
    have g : R * (P - Q) * C = A - B := by
      rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rc, Matrix.one_mul,
        Matrix.mul_assoc, rc, Matrix.mul_one]
    apply le_antisymm
    · rw [← h]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · calc
        (A - B).rank = (R * (P - Q) * C).rank := congrArg Matrix.rank g.symm
        _ ≤ (P - Q).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have total (b : Bool) : u.C * (∑ j, carried b j) * u.R = ∑ j, physical b j :=
    recovery093ChoiceSum u terms word encode weight correction p b
  have eq := preserve u.C u.R u.hrc _ _ _ _ (total false) (total true)
  refine ⟨eq, ?_, ?_⟩
  · rw [eq, ← Finset.sum_sub_distrib]
    exact choiceRankSum Finset.univ (fun j => carried false j - carried true j)
  · intro j
    exact preserve u.C u.R u.hrc _ _ _ _
      (recovery093OneChoice u terms word encode weight correction p false j)
      (recovery093OneChoice u terms word encode weight correction p true j)
end Q484.Compression.BoxInputs
