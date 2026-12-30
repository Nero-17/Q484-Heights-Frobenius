import JMapN22MD19TrustedContracts

open Q484.CrystalFull Q484.CrystalFull.N22MD19 MvPolynomial

set_option maxHeartbeats 2400000

theorem Q484.CrystalFull.N22MD19.fullIff :
    Q484.CrystalFull.N22MD19.Old ↔ Q484.CrystalFull.N22MD19.New := by
  have transport (ι σ K : Type) [Fintype ι] [Field K] [CharZero K]
      (c : K) (v w : ι → σ → K) (P : MvPolynomial (ι × Fin 3) K)
      (J : ℕ) (word : List σ) :
      (let Q := word.foldl (fun R j => polynomialField (oldField ι σ K c v w j) R) P
       Q.totalDegree ≤ P.totalDegree + word.length ∧ Q.totalDegree < P.totalDegree + J) ↔
      (let Q := word.foldl (fun R j => polynomialField (newField ι σ K c v w j) R) P
       Q.totalDegree ≤ P.totalDegree + word.length ∧ Q.totalDegree < P.totalDegree + J) := by
    have fields : oldField ι σ K c v w = newField ι σ K c v w := by
      funext j i
      obtain ⟨a, r⟩ := i
      fin_cases r <;> rfl
    have folds := congrArg
      (fun V : σ → ι × Fin 3 → MvPolynomial (ι × Fin 3) K =>
        word.foldl (fun R j => polynomialField (V j) R) P) fields
    exact Iff.of_eq (congrArg (fun Q : MvPolynomial (ι × Fin 3) K =>
      Q.totalDegree ≤ P.totalDegree + word.length ∧ Q.totalDegree < P.totalDegree + J) folds)
  constructor
  · intro h
    unfold New
    intro ι σ K _ _ _ c v w P J word hj
    exact (transport ι σ K c v w P J word).mp (h ι σ K c v w P J word hj)
  · intro h
    unfold Old
    intro ι σ K _ _ _ c v w P J word hj
    exact (transport ι σ K c v w P J word).mpr (h ι σ K c v w P J word hj)
