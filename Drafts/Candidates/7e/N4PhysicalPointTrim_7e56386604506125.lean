import Q484.MixedFull.TrimSample

theorem Q484.Mixed.n4PhysicalPointTrim :
∀ {F I V S P Cp : Type} [Field F] [Fintype I] [NormedField Cp]
    (Kv : P → Type) [∀ v, NormedField (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
    (embed : ∀ v, F →+* Kv v) (point : ∀ v, V → Kv v)
    (lift : ∀ v, Kv v →+* Cp) (x₀ : V → Cp) (δ H : ℝ)
    (π : P → Equiv.Perm I) (raw₀ : S → Matrix I I (MvPolynomial V F)) (trim : Matrix I I F),
    δ ≤ 1 → (∀ j, ‖x₀ j‖ ≤ δ/2) →
    (∀ v x, ‖lift v x‖ = ‖x‖) → (∀ v j, lift v (point v j) = x₀ j) →
    (∀ v w i j d, ‖embed v (((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial V F)) i j).coeff d)‖ ≤ (2:ℝ)^H) →
    let sample₀ := fun v w => ((Q484.Local.waveShear (π v) (raw₀ w)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    (∀ v j, ‖point v j‖ ≤ 1) ∧
    ∀ v w i j, ‖(sample₀ v w * (Q484.Local.waveShear (π v) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H := by
  intro F I V S P Cp _ _ _ Kv _ _ embed point lift x₀ δ H π raw₀ trim hδ hsmall isom hpoint hcoef sample₀
  have hx : ∀ v j, ‖point v j‖ ≤ 1 := by
    intro v j
    rw [← isom v (point v j), hpoint v j]
    exact (hsmall j).trans (by linarith)
  refine ⟨hx, ?_⟩
  intro v w i j
  exact Q484.Mixed.trimSample_unit (embed v) (point v) (π v) (raw₀ w) trim
    (B := (2 : ℝ)^H) (by positivity) (hx v) (hcoef v w) i j
