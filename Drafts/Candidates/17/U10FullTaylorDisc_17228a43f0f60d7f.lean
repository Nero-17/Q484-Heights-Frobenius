import Q484.MixedSlots.ThreeGridExpansion
import Q484.JointCrystal.PairDiscErrorN7

open Filter Topology MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem Q484.ChartPhysical.u10FullTaylorDisc :
open Q484.ChartPhysical Filter Topology MvPolynomial Matrix in
open scoped Classical Matrix in
∀ {K F Vars ι : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
  [Fintype Vars] [Fintype ι] {d N : ℕ} [NeZero N]
  (τ : F →ₐ[K] ℂ) (x : Vars → F) (b : ι → F)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K) (q : MvPolynomial (Vars ⊕ ι) K)
  (v : Fin d → Fin d → ℂ) (c : Fin d → ℂ) (g : (Fin d → ℂ) → ι → ℂ)
  (freq : Fin d → ℤ) (label : Fin d → ZMod N) (V : Matrix (Fin d) (Fin d) ℂ)
  (r R B : ℝ), 0 < r → r < R → (∀ i, τ (b i) = g c i) →
  (∀ j, AnalyticAt ℂ (fun z => g z j) c) →
  (∀ (u : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
    HasDerivAt (fun a : ℂ => g (c + ∑ i, (a • u) i • v i) j)
      (∑ i, u i * eval (Sum.elim (τ ∘ x) (g (c + ∑ l, (t • u) l • v l)))
        (MvPolynomial.map (algebraMap K ℂ) (W i j))) t) →
  let f := fun ξ : Fin d → ℂ => eval (Sum.elim (τ ∘ x) (g (c + ∑ i, ξ i • v i)))
    (MvPolynomial.map (algebraMap K ℂ) q)
  let a := fun α => eval x (MvPolynomial.map (eval₂Hom (algebraMap K F) b) (threeGridTaylor W q α))
  let phase := ZMod.stdAddChar (dotProduct (fun i => -(freq i : ZMod N)) label)
  let w := V *ᵥ (fun i => -(freq i : ℂ))
  let E := fun ξ : Fin d → ℂ => f ξ - phase * Complex.exp (∑ j, w j * ξ j)
  (∀ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) →
    DifferentiableOn ℂ (fun t : ℂ => E (t • z)) (Metric.ball 0 R)) →
  (∀ ξ, ‖ξ‖ ≤ r → ‖E ξ‖ ≤ B) →
  (∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ), HasSum (fun α => τ (a α) * ∏ j, ξ j ^ α j) (f ξ)) ∧
  ∀ α : Fin d → ℕ, ‖τ (a α) - phase * (∏ j, w j ^ α j / ((α j).factorial : ℂ))‖ ≤ B / r^(∑ i, α i) := by
  intro K F Vars ι _ _ _ _ _ _ d N _ τ x b W q v c g freq label V r R B hr hrR hb ha hd
  intro f a phase w E hdiff hbound
  have hcoeff : τ.toRingHom.comp (eval₂Hom (algebraMap K F) b) =
      eval₂Hom (algebraMap K ℂ) (g c) := by
    ext <;> simp [hb]
  have hmap : τ.toRingHom.comp ((eval x).comp
      (MvPolynomial.map (eval₂Hom (algebraMap K F) b))) =
      eval₂Hom (eval₂Hom (algebraMap K ℂ) (g c)) (τ ∘ x) := by
    rw [← hcoeff]
    ext <;> simp
  have hseries : ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => τ (a α) * ∏ j, ξ j ^ α j) (f ξ) := by
    filter_upwards [(Q484.ChartPhysical.threeGridExpansion W q (τ ∘ x) v c g ha hd).2]
      with ξ hξ
    refine hξ.congr_fun ?_
    intro α
    exact congrArg (fun z : ℂ => z * ∏ j, ξ j ^ α j)
      (DFunLike.congr_fun hmap (Q484.ChartPhysical.threeGridTaylor W q α)).symm
  exact ⟨hseries, Q484.Arch.pairDiscErrorN7 (fun α => τ (a α)) f phase w hr hrR
    hseries hdiff hbound⟩
