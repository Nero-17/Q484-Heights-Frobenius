import Q484.Crystal.LocalGammaCompat23
import Q484.MixedSlots.ThreeGridDSlotN7

open Q484.Crystal Q484.Crystal.NeroFirstCopy MvPolynomial in
theorem Q484.Crystal.NeroFirstCopy.u10FullTaylorGammaRows :
∀ {I J L C U : Type} [Fintype I] [Fintype J] [Field L] [NormedField C] [NormedField U]
  {d : ℕ} (e : Coord I J ≃ Fin d) (τ : L →+* C)
  (Γ₀ : Label I J × Fin 5 → fixedUniqueClosure τ)
  (V : Label I J → Matrix (Fin 2) (Fin 2) C)
  (hΓ : ∀ l, fiveShears (fun i => (fixedUniqueClosure τ).subtype (Γ₀ (l,i))) = V l)
  (he : ∀ l l', V l = V l' → ∀ i, Γ₀ (l,i) = Γ₀ (l',i))
  (ρ : fixedUniqueClosure τ →+* U) (hi : Isometry ρ)
  (embed : L →+* U) (hc : ∀ x, ρ (fixedUniqueClosureMap τ x) = embed x),
  let M := (receivePolynomial e (receiveShears L)).map (eval₂Hom embed (ρ ∘ Γ₀))
  (∀ l l', V l = V l' → ∀ i, ρ (Γ₀ (l,i)) = ρ (Γ₀ (l',i))) ∧
  M = (receiveMatrix e 1 (fun l => fiveShears (fun i => Γ₀ (l,i)))).map ρ ∧
  ∀ l (a : Fin 2) j, ‖M (threeGridDSlotN7 e l a) j‖ =
    ‖receiveMatrix e 1 V (threeGridDSlotN7 e l a) j‖ := by
  intro I J L C U _ _ _ _ _ d e τ Γ₀ V hΓ he ρ hi embed hc M
  let P := receivePolynomial e (receiveShears L)
  let A := P.map (eval₂Hom (fixedUniqueClosureMap τ) Γ₀)
  have em : eval₂Hom embed (ρ ∘ Γ₀) =
      ρ.comp (eval₂Hom (fixedUniqueClosureMap τ) Γ₀) := by
    ext <;> simp [hc]
  have hm : M = A.map ρ := by
    dsimp only [M]
    rw [em]
    rfl
  have hv : A.map (fixedUniqueClosure τ).subtype = receiveMatrix e 1 V := by
    have ec : eval₂Hom τ (fun i => (fixedUniqueClosure τ).subtype (Γ₀ i)) =
        (fixedUniqueClosure τ).subtype.comp (eval₂Hom (fixedUniqueClosureMap τ) Γ₀) := by
      ext <;> simp
    have h := receiveShears_map L e τ (fun i => (fixedUniqueClosure τ).subtype (Γ₀ i))
    rw [ec, funext hΓ] at h
    exact h
  refine ⟨fun l l' h i => congrArg ρ (he l l' h i), ?_, ?_⟩
  · rw [hm]
    exact congrArg (fun B => Matrix.map B ρ) (receiveShears_map L e (fixedUniqueClosureMap τ) Γ₀)
  · intro l a j
    rw [hm, ← hv]
    have hn := hi.dist_eq (A (threeGridDSlotN7 e l a) j) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at hn
    exact hn
