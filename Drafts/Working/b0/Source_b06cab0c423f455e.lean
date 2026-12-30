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
  obtain ⟨σ, fix, hq'⟩ := uniform N hN q hq t ht
  refine ⟨σ, hq', ?_, ?_, ?_⟩
  · intro i
    refine ⟨fix _ (hl i), ?_, ?_⟩
    · rw [map_add, hq', fix _ (hl i), add_right_comm]
    · exact (smul_add N q (label i)).trans (by rw [hq, hl, add_zero])
  · rintro ⟨i⟩ ζ hζ
    let y : productPoints A T Ω := (0, Additive.ofMul (fun _ => ζ))
    have hy : N • y = 0 := by
      apply Prod.ext
      · change N • (0 : A.pointsOver Ω) = 0
        simp
      · change N • Additive.ofMul (fun _ : T => ζ) = 0
        apply Additive.toMul.injective
        funext j
        simp [hζ]
    exact congrArg (fun p : productPoints A T Ω => (p.2.toMul i : Ω)) (fix y hy)
  · intro h i
    apply Additive.toMul.injective
    funext j
    exact isEmptyElim j
end Q484.Mixed
