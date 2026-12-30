import JMapN22MD19VecDegree
import JMapN22ManyWeightedIterate
import JMapN22SpecializeWeightedDegree

open Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 2400000

theorem Q484.CrystalFull.n22TransportMixedDegree :
open Q484.CrystalFull MvPolynomial in
∀ (ι σ τ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F]
  (colour : ι → σ) (A B : σ → Polynomial F) (base : σ → F)
  (P : MvPolynomial (ι × Fin 3) F) (d₀ H j J : ℕ)
  (_ : P.totalDegree ≤ d₀) (_ : j ≤ H)
  (c : F) (v w : ι → τ → F) (word : List τ) (_ : word.length < J),
  let S := aeval (jetManyVars base) ((jetManyField colour A B)^[j] (rename Sum.inl P))
  let Q := word.foldl (fun R a => polynomialField (Q484.CrystalFull.N22MD19.oldField ι τ F c v w a) R) S
  S.totalDegree ≤ d₀ + 2*j ∧ Q.totalDegree ≤ d₀ + 2*H + word.length ∧
    Q.totalDegree < d₀ + 2*H + J := by
  intro ι σ τ F _ _ _ _ colour A B base P d₀ H j J hP hj c v w word hword S Q
  have hs : S.totalDegree ≤ P.totalDegree + 2*j :=
    n22SpecializeWeightedDegree ι σ F base
      ((jetManyField colour A B)^[j] (rename Sum.inl P)) (P.totalDegree + 2*j)
      (n22ManyWeightedIterate ι σ F colour A B P j)
  have hold := Q484.CrystalFull.N22MD19.recoverOld
  unfold Q484.CrystalFull.N22MD19.Old at hold
  have hq : Q.totalDegree ≤ S.totalDegree + word.length ∧
      Q.totalDegree < S.totalDegree + J :=
    hold ι τ F c v w S J word hword
  omega
