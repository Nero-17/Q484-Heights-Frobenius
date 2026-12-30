import JV10Path1720
noncomputable section
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem twoSidedRank {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (C : Matrix X Y ℂ) (R : Matrix Y X ℂ)
    (rc : R * C = 1) (A : Matrix Y Y ℂ) :
    (C * A * R).rank = A.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : R * (C * A * R) * C = A := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rc, Matrix.one_mul,
        Matrix.mul_assoc, rc, Matrix.mul_one]
    calc
      A.rank = (R * (C * A * R) * C).rank := congrArg Matrix.rank h.symm
      _ ≤ (C * A * R).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem recovery087WeightedStations {ι τ : Type} (s : Finset ι) (t : Finset τ)
    (a : ι → List Ξ) (b : τ → List Ξ) (v : ι → ℂ) (w : τ → ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    u.C * ((∑ i ∈ s, v i • ((a i).map T).prod) *
      (∑ j ∈ t, w j • ((b j).map T).prod)) * u.R =
      (∑ i ∈ s, v i • ((a i).map u.data.1).prod) *
      (∑ j ∈ t, w j • ((b j).map u.data.1).prod) := by
  letI := u.finΛ
  letI := u.decΛ
  intro T
  rw [← weightedPathRecovery1720 u s v a, ← weightedPathRecovery1720 u t w b]
  rw [← Matrix.mul_assoc _ (u.C * _) u.R, ← Matrix.mul_assoc _ u.C _, Matrix.mul_assoc _ u.R u.C,
    u.hrc, Matrix.mul_one]
  simp only [T, Matrix.mul_assoc]

theorem recovery093AllChoices {s : ℕ} (count : Fin s → ℕ)
    (word : ∀ i, Option (Fin (count i)) → List Ξ)
    (weight : ∀ i, Option (Fin (count i)) → ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let path := fun p : ∀ i, Option (Fin (count i)) =>
      (List.ofFn (fun i => word i (p i))).flatten
    let coeff := fun p : ∀ i, Option (Fin (count i)) =>
      (List.ofFn (fun i => weight i (p i))).prod
    u.C * (∑ p, coeff p • ((path p).map (fun j => u.R * u.data.1 j * u.C)).prod) *
      u.R = ∑ p, coeff p • ((path p).map u.data.1).prod := by
  letI := u.finΛ
  letI := u.decΛ
  intro path coeff
  exact weightedPathRecovery1720 u Finset.univ coeff path

theorem recovery101WeightedDifference {ι : Type} (s : Finset ι) (path : ι → List Ξ)
    (v w : ι → ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    ((∑ i ∈ s, v i • ((path i).map u.data.1).prod) -
      (∑ i ∈ s, w i • ((path i).map u.data.1).prod)).rank =
    ((∑ i ∈ s, v i • ((path i).map T).prod) -
      (∑ i ∈ s, w i • ((path i).map T).prod)).rank := by
  letI := u.finΛ
  letI := u.decΛ
  intro T
  rw [← weightedPathRecovery1720 u s v path, ← weightedPathRecovery1720 u s w path,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact twoSidedRank u.C u.R u.hrc _
end Q484.Compression.BoxInputs
end
