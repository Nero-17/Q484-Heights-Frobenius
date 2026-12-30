import Q484.Upper.FieldSlice
namespace Q484.Upper
open Q484.Compression Q484.Spectral
open scoped Classical

theorem earlyN5PackedTerms155 {K X Ξ S : Type} [Field K] [Fintype X] [DecidableEq X]
    (q : Finset ℕ) (v : S → ℕ → K)
    (terms : S → List (K × List (S × ↥q)))
    (hs : ∀ (U : S × ↥q → Matrix X X K) (a : S),
      fieldStation U (terms a) = ∑ j : ↥q, v a j • U (a,j))
    (σ : K →+* ℂ) (digits : S → ℤ → List Ξ) (u : S → ℕ → ℤ)
    (Z : Ξ → Matrix X X K) (corr : S → Matrix X X K) :
    let letters := fun l : S × ↥q => ((digits l.1 (u l.1 l.2)).map Z).prod
    ∀ t, station (fun l => (letters l).map σ) ((terms t).map fun c => (σ c.1,c.2)) +
      (corr t).map σ =
      (∑ a ∈ q, σ (v t a) • ((digits t (u t a)).map (fun j => (Z j).map σ)).prod) +
        (corr t).map σ := by
  intro letters t
  have prod (w : List Ξ) : (w.map Z).prod.map σ =
      (w.map fun j => (Z j).map σ).prod := by
    induction w with
    | nil =>
      ext i j : 1
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, ← ih]
      ext i j : 1
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [← fieldStation_map, hs, ← Finset.sum_coe_sort q
    (fun a => σ (v t a) • ((digits t (u t a)).map (fun j => (Z j).map σ)).prod)]
  apply congrArg (fun M => M + (corr t).map σ)
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun M : Matrix X X ℂ => σ (v t a) * M i j) (prod (digits t (u t a)))

end Q484.Upper
