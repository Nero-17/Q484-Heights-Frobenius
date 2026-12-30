import Q484.MixedFull.Character
import Q484.MixedFull.ArbitraryData

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

theorem Q484.Mixed.u10UniformCharacterAllNodes :
open Q484.Mixed Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut in
open scoped Classical in
∀ {F : Type} [Field F] [NumberField F] {k d m : ℕ} [NeZero (m^k)]
    (σ : F →+* ℂ) (ζ : F), σ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) → ζ ^ (m^k) = 1 →
    let G := Multiplicative (Fin d → ZMod (m^k))
    let Rows := Fin k × Fin ⌈(X m)^3⌉₊
    let Ax := JetIndex d (jetOrder m) × G
    ∃ χ : G → G →* Fˣ, Function.Injective χ ∧
      (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a y, (χ a y : F) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
      (∀ r : Rows, Function.Bijective (divisionQ (N := m^k) (d := d) r)) ∧
      (∀ r : Rows, ∀ a b : G, divisionQ r (a*b) = divisionQ r a + divisionQ r b) ∧
      ∀ {Base Vars : Type} [Field Base] [Algebra Base F] [Fintype Vars]
        (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
        (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (φ : F →ₐ[ℚ] ℂ)
        (tensor : (Fin k → Fin d) → MvPolynomial Vars Base) (x : Vars → ℤ)
        (poly : Rows → BoundedFrequency d m → Matrix Ax Ax (MvPolynomial Vars F))
        (W : Fin k → Matrix (Fin d) (Fin d) ℂ),
        ArbitraryData (m := m) (k := k) (d := d) D E target power K C g φ tensor x poly W →
        let X₀ := fun j => (x j : F)
        let h₁ := fun i => MvPolynomial.eval X₀ (MvPolynomial.map (algebraMap Base F) (tensor i))
        let left := fun r u => (poly r u).map (MvPolynomial.eval X₀)
        LocalModel D E target power K C g (weightedSampleDirection φ tensor x W)
          φ.toRingHom divisionQ (fun _ => χ) h₁ ζ left := by
  intro F _ _ k d m _ σ ζ hζ hroot G Rows Ax
  obtain ⟨χ, hinj, hmul, hval⟩ := Q484.Mixed.divisionCharacter d σ ζ hζ hroot
  refine ⟨χ, hinj, hmul, hval, Q484.Mixed.divisionQ_bijective, Q484.Mixed.divisionQ_mul, ?_⟩
  intro Base Vars _ _ _ D E target power K C g φ tensor x poly W data
  exact Q484.Mixed.ArbitraryData.model (m := m) (k := k) (d := d)
    D E target power K C g φ σ χ tensor x ζ poly W hinj hζ hroot hval data
