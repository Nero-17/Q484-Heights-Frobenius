import Q484.HeightGrid.Samples

namespace Q484.HeightGrid
open Q484.Height

theorem n17GeomSection : ∀ {I J H A : Type} [AddCommGroup A]
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (τ : ℂ) (hτ : τ ≠ 0)
    (row col : J → I) (n : ℂ) (l : I → ℂ × ℂ) (χ : I → ℂ) (g : J → ℂ)
    (expE : (ℂ × ℂ) →+ A) (sectionValue : A → ℂ → ℂ)
    (θ ξ : Q484.Height.PeriodLabels I J H)
    (x : ℂ) (T : I → A) (ρ : J → ℂ) (pure : H → A)
    (labels : Q484.Height.complexSampleArguments Ω τ expE θ = (x,T,ρ,pure)),
    let q := fun j => (l (col j)).1
    let u := Q484.Height.complexSampleArguments Ω τ expE
      (θ + (Q484.Height.complexSampleMatrix Ω τ hτ row n l q (χ ∘ col) g).symm ξ)
    let W := fun i => u.2.1 i + expE ((n * u.1) • l i)
    let V := fun i => T i + expE (ξ.2.1 i + (n * x) • l i)
    u.1 = x + ξ.1 ∧ W = V ∧
    (∀ k, u.2.2.2 k = pure k + expE (ξ.2.2.2 k)) ∧
    ∀ j, u.2.2.1 j * Complex.exp (n * u.1 * g j) * sectionValue (W (row j)) (q j) =
      ρ j * Complex.exp (ξ.2.2.1 j - χ (col j) * (ξ.2.1 (row j)).1 +
        q j * (ξ.2.1 (row j)).2 + n * x * g j) * sectionValue (V (row j)) (q j) := by
  intro I J H A _ Ω τ hτ row col n l χ g expE sectionValue θ ξ x T ρ pure labels
  intro q u W V
  have hx : θ.1 = x := congrArg Prod.fst labels
  have hT : (fun i => expE (Ω (θ.2.1 i))) = T :=
    congrArg (fun z => z.2.1) labels
  have hρ : (fun j => Complex.exp (τ * θ.2.2.1 j)) = ρ :=
    congrArg (fun z => z.2.2.1) labels
  have hp : (fun k => expE (Ω (θ.2.2.2 k))) = pure :=
    congrArg (fun z => z.2.2.2) labels
  have hu := complexSample_translate Ω τ hτ row n l q (χ ∘ col) g expE θ ξ
  have hW : W = V := by
    funext i
    unfold W V u
    rw [hu]
    simp only [hx, ← hT]
    rw [add_assoc, ← map_add]
    congr 2
    rw [mul_add, add_smul]
    abel
  refine ⟨?_, hW, ?_, ?_⟩
  · unfold u
    rw [hu, hx]
  · intro k
    unfold u
    rw [hu, ← hp]
  · intro j
    rw [hW]
    unfold u
    rw [hu]
    simp only [Function.comp_apply, hx, ← hρ]
    rw [mul_assoc (Complex.exp (τ * θ.2.2.1 j)), ← Complex.exp_add]
    congr 3 <;> ring

end Q484.HeightGrid
