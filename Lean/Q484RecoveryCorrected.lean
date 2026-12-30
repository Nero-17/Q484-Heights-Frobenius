import Q484RecoveryPairWeighted
noncomputable section
namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem correctedChain {X Y I : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (C : Matrix X Y ℂ) (R : Matrix Y X ℂ) (rc : R * C = 1) (cr : C * R = 1)
    (A : I → Matrix X X ℂ) (B : I → Matrix Y Y ℂ)
    (h : ∀ i, C * B i * R = A i) (p : List I) :
    C * (p.map B).prod * R = (p.map A).prod := by
  induction p with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.mul_one, cr]
  | cons i p ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← h i, ← ih]
    rw [← Matrix.mul_assoc _ (C * _) R, ← Matrix.mul_assoc _ C _,
      Matrix.mul_assoc _ R C, rc, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem recovery093Corrected {I L : Type} (terms : I → Finset L)
    (word : I → L → List Ξ) (weight : I → L → ℂ)
    (correction : I → Matrix X X ℂ) (p : List I) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    let physical := fun i => correction i +
      ∑ l ∈ terms i, weight i l • ((word i l).map u.data.1).prod
    let carried := fun i => u.R * correction i * u.C +
      ∑ l ∈ terms i, weight i l • ((word i l).map T).prod
    u.C * (p.map carried).prod * u.R = (p.map physical).prod := by
  letI := u.finΛ
  letI := u.decΛ
  intro T physical carried
  refine correctedChain u.C u.R u.hrc u.hcr physical carried ?_ p
  intro i
  dsimp only [physical, carried, T]
  rw [Matrix.mul_add, Matrix.add_mul, weightedPathRecovery1720 u (terms i) (weight i) (word i)]
  rw [← Matrix.mul_assoc u.C, ← Matrix.mul_assoc u.C, u.hcr, Matrix.one_mul,
    Matrix.mul_assoc, u.hcr, Matrix.mul_one]

theorem recovery087CorrectedPair {I L : Type} (terms : I → Finset L)
    (word : I → L → List Ξ) (weight : I → L → ℂ)
    (correction : I → Matrix X X ℂ) (i j : I) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun a => u.R * u.data.1 a * u.C
    let pure := fun a => ∑ l ∈ terms a, weight a l • ((word a l).map T).prod
    let error := fun a => u.R * correction a * u.C
    let original := fun a => ∑ l ∈ terms a, weight a l • ((word a l).map u.data.1).prod
    u.C * ((error i + pure i) * (error j + pure j) - pure i * pure j) * u.R =
      correction i * (correction j + original j) + original i * correction j := by
  letI := u.finΛ
  letI := u.decΛ
  intro T pure error original
  have both := recovery093Corrected u terms word weight correction [i,j]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one] at both
  have bare := recovery087WeightedStations u (terms i) (terms j) (word i) (word j)
    (weight i) (weight j)
  change u.C * ((error i + pure i) * (error j + pure j)) * u.R =
    (correction i + original i) * (correction j + original j) at both
  change u.C * (pure i * pure j) * u.R = original i * original j at bare
  rw [Matrix.mul_sub, Matrix.sub_mul, both, bare, Matrix.add_mul,
    Matrix.mul_add (original i), ← add_assoc, add_sub_cancel_right]

end Q484.Compression.BoxInputs
end
