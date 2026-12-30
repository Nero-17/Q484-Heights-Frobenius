import Q484.CrystalFull.JetElliptic
import Q484.CrystalFull.JetDegree

namespace Q484.CrystalFull.N22MD19

def Old : Prop :=
open Q484.CrystalFull MvPolynomial in
∀ (ι σ K : Type) [Fintype ι] [Field K] [CharZero K]
  (c : K) (v w : ι → σ → K)
  (P : MvPolynomial (ι × Fin 3) K) (J : ℕ) (word : List σ) (_ : word.length < J),
  let V : σ → ι × Fin 3 → MvPolynomial (ι × Fin 3) K :=
    fun j i => match i with
      | (a,0) => X (a,1) * C (v a j)
      | (a,1) => (6 * X (a,0) ^ 2 - C c) * C (v a j)
      | (a,2) => X (a,0) * C (v a j) + C (w a j)
  let Q := word.foldl (fun R j => polynomialField (V j) R) P
  Q.totalDegree ≤ P.totalDegree + word.length ∧ Q.totalDegree < P.totalDegree + J

def New : Prop :=
open Q484.CrystalFull MvPolynomial in
∀ (ι σ K : Type) [Fintype ι] [Field K] [CharZero K]
  (c : K) (v w : ι → σ → K)
  (P : MvPolynomial (ι × Fin 3) K) (J : ℕ) (word : List σ) (_ : word.length < J),
  let V : σ → ι × Fin 3 → MvPolynomial (ι × Fin 3) K :=
    fun j i =>
      Matrix.vecCons (X (i.1,1) * C (v i.1 j))
        (Matrix.vecCons ((6 * X (i.1,0) ^ 2 - C c) * C (v i.1 j))
          (Matrix.vecCons (X (i.1,0) * C (v i.1 j) + C (w i.1 j)) Matrix.vecEmpty)) i.2
  let Q := word.foldl (fun R j => polynomialField (V j) R) P
  Q.totalDegree ≤ P.totalDegree + word.length ∧ Q.totalDegree < P.totalDegree + J

open MvPolynomial

noncomputable def oldField (ι σ K : Type) [Fintype ι] [Field K] [CharZero K]
    (c : K) (v w : ι → σ → K) :
    σ → ι × Fin 3 → MvPolynomial (ι × Fin 3) K :=
    fun j i => match i with
      | (a,0) => X (a,1) * C (v a j)
      | (a,1) => (6 * X (a,0) ^ 2 - C c) * C (v a j)
      | (a,2) => X (a,0) * C (v a j) + C (w a j)

noncomputable def newField (ι σ K : Type) [Fintype ι] [Field K] [CharZero K]
    (c : K) (v w : ι → σ → K) :
    σ → ι × Fin 3 → MvPolynomial (ι × Fin 3) K :=
    fun j i =>
      Matrix.vecCons (X (i.1,1) * C (v i.1 j))
        (Matrix.vecCons ((6 * X (i.1,0) ^ 2 - C c) * C (v i.1 j))
          (Matrix.vecCons (X (i.1,0) * C (v i.1 j) + C (w i.1 j)) Matrix.vecEmpty)) i.2

end Q484.CrystalFull.N22MD19
