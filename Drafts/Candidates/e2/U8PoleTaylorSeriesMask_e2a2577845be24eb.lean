import AtlasN9OffsetTaylorFW
namespace Q484.Local
open scoped Classical
set_option maxHeartbeats 2000000
open Q484.Arch MvPolynomial
theorem u8PoleTaylorSeriesMask : (open Q484.Local Q484.Arch MvPolynomial in open scoped Classical in
∀ {F K R T Y : Type} [Field F] [NormedField K] [DecidableEq R]
    {d J : ℕ} (jets : Finset (Fin d → ℕ)) (e : Y ≃ R × ↥jets)
    (π : Equiv.Perm Y) (φ : F →+* K) (x : T → K)
    (pole unused : R → Prop)
    (a : R → (Fin d → ℕ) → K)
    (b : R → (Fin d → ℕ) → (T →₀ ℕ) → MvPolynomial T F)
    (keep : Finset (T →₀ ℕ)) (δ m : ℝ)
    (gauss : ∀ i, ¬pole i → ¬unused i → ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ u,
      ‖eval x (MvPolynomial.map φ (b i k u))‖ * δ ^ (∑ l ∈ u.support, u l) ≤ (2 : ℝ) ^ m)
    (series : ∀ i, ¬pole i → ¬unused i → ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J →
      HasSum (fun u => eval x (MvPolynomial.map φ (b i k u)) *
        ∏ l ∈ u.support, x l ^ u l) (a i k)),
    let av := fun i k => if pole i ∨ unused i then 0 else a i k
    let coeff := fun i k u => if pole i ∨ unused i then 0 else b i k u
    let trunc := fun i k => ∑ u ∈ keep, b i k u * monomial u (1 : F)
    (∀ i (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ u,
      ‖eval x (MvPolynomial.map φ (coeff i k u))‖ * δ ^ (∑ l ∈ u.support, u l) ≤ (2 : ℝ) ^ m) ∧
    (∀ i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      HasSum (fun u => eval x (MvPolynomial.map φ (coeff i k u)) *
        ∏ l ∈ u.support, x l ^ u l) (av i k)) ∧
    (∀ i k, (∑ u ∈ keep, coeff i k u * monomial u (1 : F)) =
      if unused i then 0 else if pole i then 0 else trunc i k) ∧
    (waveShear π ((polyGridJet jets (fun i k =>
      ∑ u ∈ keep, coeff i k u * monomial u (1 : F))).submatrix e e)).map (MvPolynomial.map φ) =
    (waveShear π ((polyGridJet jets (fun i k =>
      if unused i then 0 else if pole i then 0 else trunc i k)).submatrix e e)).map (MvPolynomial.map φ)) := by
  intro F K R T Y _ _ _ d J jets e π φ x pole unused a b keep δ m gauss series av coeff trunc
  have ht : ∀ i k, (∑ u ∈ keep, coeff i k u * monomial u (1 : F)) =
      if unused i then 0 else if pole i then 0 else trunc i k := by
    intro i k
    by_cases hu : unused i
    · simp [coeff, hu]
    · by_cases hp : pole i <;> simp [coeff, hu, hp, trunc]
  refine ⟨?_, ?_, ht, ?_⟩
  · intro i k hk u
    by_cases hi : pole i ∨ unused i
    · simp only [coeff, if_pos hi, map_zero, norm_zero, zero_mul]
      positivity
    · simpa only [coeff, if_neg hi] using gauss i (fun h => hi (.inl h)) (fun h => hi (.inr h)) k hk u
  · intro i k hk
    by_cases hi : pole i ∨ unused i
    · simp only [coeff, av, if_pos hi, map_zero, zero_mul]
      exact hasSum_zero
    · simpa only [coeff, av, if_neg hi] using series i (fun h => hi (.inl h)) (fun h => hi (.inr h)) k hk
  · simp_rw [ht]
end Q484.Local
