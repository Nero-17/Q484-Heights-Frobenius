import Q484.SignedFull.RegActualEmbedding

namespace Q484.Signed

theorem n4AnchoredFiberSection : ∀ {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] [IsScalarTower ℚ Base F] [FiniteDimensional Base F] [IsGalois Base F]
    (σ₀ : F →ₐ[ℚ] ℂ),
  let res := fun (φ : F →ₐ[ℚ] ℂ) (a : Base) => φ (algebraMap Base F a)
  ∃ sectionMap : Set.range res → (F →ₐ[ℚ] ℂ),
    sectionMap ⟨res σ₀, σ₀, rfl⟩ = σ₀ ∧
    (∀ z, res (sectionMap z) = z.val) ∧
    (∀ φ : F →ₐ[ℚ] ℂ, ∃! g : F ≃ₐ[Base] F,
      Q484.Quant.orbitEmbedding (sectionMap ⟨res φ, φ, rfl⟩) g = φ) ∧
    ∀ {J : Type} (P : J → (F →ₐ[ℚ] ℂ) → Prop),
      (∀ z : Set.range res, ∀ j : J, ∃ τ : F →ₐ[ℚ] ℂ, res τ = z.val ∧
        ∀ g : F ≃ₐ[Base] F, P j (Q484.Quant.orbitEmbedding τ g)) →
      (∀ z : Set.range res, ∀ j : J, ∀ g : F ≃ₐ[Base] F,
        P j (Q484.Quant.orbitEmbedding (sectionMap z) g)) ∧
      (∀ j : J, ∀ φ : F →ₐ[ℚ] ℂ, P j φ) := by
  classical
  intro Base F _ _ _ _ _ _ _ _ σ₀ res
  let sectionMap := fun z : Set.range res =>
    if res σ₀ = z.val then σ₀ else Classical.choose z.property
  have hs (z : Set.range res) : res (sectionMap z) = z.val := by
    unfold sectionMap
    split
    · assumption
    · exact Classical.choose_spec z.property
  refine ⟨sectionMap, ?_, hs, ?_, ?_⟩
  · exact if_pos rfl
  · intro φ
    let z : Set.range res := ⟨res φ, φ, rfl⟩
    obtain ⟨g, hg⟩ := regActualConjugate (Base := Base) (sectionMap z) φ
      (fun a => congrFun (hs z).symm a)
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    exact Q484.Quant.orbitEmbedding_injective (F := Base) (sectionMap z) (hg'.trans hg.symm)
  · intro J P h
    have allφ (j : J) (φ : F →ₐ[ℚ] ℂ) : P j φ := by
      obtain ⟨τ, hτ, hmodel⟩ := h ⟨res φ, φ, rfl⟩ j
      obtain ⟨g, hg⟩ := regActualConjugate (Base := Base) τ φ
        (fun a => congrFun hτ.symm a)
      rw [← hg]
      exact hmodel g
    exact ⟨fun _ j _ => allφ j _, allφ⟩

end Q484.Signed
