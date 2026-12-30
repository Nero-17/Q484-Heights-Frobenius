import Q484.Mixed.SchemeRemond
namespace Q484.Mixed
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem bench15_B05 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A : AbelianVariety K} (T : Type) (R : A.points × Additive (T → Kˣ)) (c : ℕ)
    (uniform : ∀ N : ℕ, 0 < N → ∀ q : productPoints A T Ω,
      N • q = extendMarked A T R → ∀ t : productPoints A T Ω, N • t = 0 →
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
        act A T σ q = q + c • t)
    (N : ℕ) (hN : 0 < N) (q : productPoints A T Ω)
    (hq : N • q = extendMarked A T R)
    {I : Type} (label : I → productPoints A T Ω) (hl : ∀ i, N • label i = 0)
    (t : productPoints A T Ω) (ht : N • t = 0) :
    ∃ σ : Ω ≃ₐ[K] Ω, act A T σ q = q + c • t ∧
      (∀ i, act A T σ (label i) = label i ∧
        act A T σ (q + label i) = (q + label i) + c • t ∧
        N • (q + label i) = extendMarked A T R) ∧
      (Nonempty T → ∀ ζ : Ωˣ, ζ ^ N = 1 → σ (ζ : Ω) = (ζ : Ω)) ∧
      (IsEmpty T → ∀ i, (label i).2 = 0) := by
  obtain ⟨σ, hfix, hqσ⟩ := uniform N hN q hq t ht
  refine ⟨σ, hqσ, ?_, ?_, ?_⟩
  · intro i
    have hi := hfix (label i) (hl i)
    refine ⟨hi, ?_, ?_⟩
    · rw [map_add, hqσ, hi, add_right_comm]
    · rw [nsmul_add, hq, hl, add_zero]
  · rintro ⟨j⟩ ζ hζ
    have htor : N • ((0, Additive.ofMul (fun _ : T => ζ)) : productPoints A T Ω) = 0 := by
      apply Prod.ext
      · simp
      · change N • Additive.ofMul (fun _ : T => ζ) = 0
        apply Additive.toMul.injective
        funext i
        simp [hζ]
    have h := congrArg (fun p : productPoints A T Ω => ((Additive.toMul p.2) j : Ω)) (hfix _ htor)
    simpa [act] using h
  · intro he i
    apply Additive.toMul.injective
    funext j
    exact isEmptyElim j

end Q484.Mixed
