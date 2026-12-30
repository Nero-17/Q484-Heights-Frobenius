import JMapN22TransportMixedDegree

open Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 2800000

theorem Q484.CrystalFull.n22TransportMixedSum :
open Q484.CrystalFull MvPolynomial in
∀ (ι σ τ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F]
  (colour : ι → σ) (A B : σ → Polynomial F) (base : σ → F)
  (P : MvPolynomial (ι × Fin 3) F) (d₀ H J : ℕ) (_ : P.totalDegree ≤ d₀)
  (u c : F) (v w : ι → τ → F) (word : List τ) (_ : word.length < J),
  let S := aeval (jetManyVars base)
    (transportPolynomial (jetManyField colour A B) (rename Sum.inl P) u H)
  let Q := word.foldl (fun R a => polynomialField (Q484.CrystalFull.N22MD19.oldField ι τ F c v w a) R) S
  S.totalDegree ≤ d₀ + 2*H ∧
    Q = (∑ j ∈ Finset.range (H+1), C (u^j / (j.factorial : F)) *
      word.foldl (fun R a => polynomialField (Q484.CrystalFull.N22MD19.oldField ι τ F c v w a) R)
        (aeval (jetManyVars base) ((jetManyField colour A B)^[j] (rename Sum.inl P)))) ∧
    Q.totalDegree ≤ d₀ + 2*H + word.length ∧ Q.totalDegree < d₀ + 2*H + J := by
  intro ι σ τ F _ _ _ _ colour A B base P d₀ H J hP u c v w word hword S Q
  let R := MvPolynomial (ι × Fin 3) F
  let T : ℕ → R := fun j => aeval (jetManyVars base)
    ((jetManyField colour A B)^[j] (rename Sum.inl P))
  let a : ℕ → F := fun j => u^j / (j.factorial : F)
  let D := fun x : τ => polynomialField (Q484.CrystalFull.N22MD19.oldField ι τ F c v w x)
  have hS : S = ∑ j ∈ Finset.range (H+1), C (a j) * T j := by
    unfold S transportPolynomial
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, aeval_C]
    rfl
  have lin (l : List τ) (g : ℕ → R) :
      l.foldl (fun p x => D x p) (∑ j ∈ Finset.range (H+1), C (a j) * g j) =
      ∑ j ∈ Finset.range (H+1), C (a j) * l.foldl (fun p x => D x p) (g j) := by
    induction l generalizing g with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have step : D x (∑ j ∈ Finset.range (H+1), C (a j) * g j) =
          ∑ j ∈ Finset.range (H+1), C (a j) * D x (g j) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
        exact (D x).toLinearMap.map_smul _ _
      rw [step]
      exact ih (fun j => D x (g j))
  have hQ : Q = ∑ j ∈ Finset.range (H+1), C (a j) *
      word.foldl (fun p x => D x p) (T j) := by
    unfold Q
    rw [hS]
    exact lin word T
  have bound (g : ℕ → R) (n : ℕ) (hg : ∀ j ≤ H, (g j).totalDegree ≤ n) :
      (∑ j ∈ Finset.range (H+1), C (a j) * g j).totalDegree ≤ n := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact hg j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hq : Q.totalDegree ≤ d₀ + 2*H + word.length := by
    rw [hQ]
    refine bound (fun j => word.foldl (fun p x => D x p) (T j)) _ ?_
    intro j hj
    exact (n22TransportMixedDegree ι σ τ F colour A B base P d₀ H j J hP hj c v w word hword).2.1
  refine ⟨?_, hQ, hq, lt_of_le_of_lt hq (Nat.add_lt_add_left hword _)⟩
  rw [hS]
  refine bound T _ ?_
  intro j hj
  exact (n22TransportMixedDegree ι σ τ F colour A B base P d₀ H j J hP hj c v w word hword).1.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hj) _)
