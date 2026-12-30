import Q484.CompareFull.AutoData
import Q484.MixedFull.BoxRank
import Q484.Arch.Frequency

open Q484.CompareFull Q484.Mixed Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut
open scoped Classical
namespace Q484.CompareFull
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2304

theorem u10BoxPrice :
  ∀ {F : Type} [Field F] {k d m : ℕ} [NeZero (m^k)] [NumberField F] {Base Vars : Type} [Field Base] [Algebra Base F]
    [Fintype Vars] (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (φ : F →ₐ[ℚ] ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars Base) (x : Vars → ℤ)
    (poly : (Fin k × Fin ⌈(X m)^3⌉₊) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (MvPolynomial Vars F))
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (V : Fin k → Matrix (Fin d) (Fin d) ℂ) (L b : ℕ)
    (ε W : (Fin k × Fin ⌈(X m)^3⌉₊) → BoundedFrequency d m → ℝ),
    (∀ t, V t * M t = 1) →
    (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) →
    (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) →
    0 < L → 1 ≤ smoothR m →
    (2:ℝ)^30 * ((2*d+b : ℕ) : ℝ) ≤ K →
    let R := ⌊smoothR m⌋₊
    L * R^40 ≤ m^k →
    let X₀ := fun j => (x j : F)
    let left := fun (r : (Fin k × Fin ⌈(X m)^3⌉₊)) (u : BoundedFrequency d m) => (poly r u).map (MvPolynomial.eval X₀)
    let P := (m:ℝ)*D^(2*exponent d k)
    (↑(3 * (L * R ^ 40) : ℕ) : ℝ) ≤ P*(smoothR m)^C →
    (∀ r u,
      let basis := signedColumns (jetOrder m) (fun x : (Multiplicative (Fin d → ZMod (m^k))) => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix (JetIndex d (jetOrder m) × (Fin d → Fin (m^k))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ) (err : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ) (B Z : Matrix (JetIndex d (jetOrder m) × (Fin d → Fin (m^k))) (JetIndex d (jetOrder m) × (Fin d → Fin (m^k))) ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+b) * Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε r u ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W r u) →
    (∀ r u, ε r u ≤ (2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4))))) →
    (∀ r u, W r u ≤ (2:ℝ)^(P*(smoothR m)^C)) →
    AutoData (m := m) D E target power K C g φ tensor x poly M := by
  intro F _ k d m _ _ Base Vars _ _ _ D E target power K C g φ tensor x poly M V L b ε W
  intro hVM hM hV hl hs hk R hn X₀ left P side boxes small price
  have hr : 0 < R := Nat.floor_pos.mpr hs
  refine ⟨V, JetIndex d (jetOrder m) × (Fin d → ℕ),
    fun _ => frequencyBox L R, 3 * (L * R ^ 40),
    hVM, hM, hV, by positivity, ?_, ?_⟩
  · intro r i j eq a
    change (i.1, fun l => axisLabel L R (i.2 l)) =
      (j.1, fun l => axisLabel L R (j.2 l)) at eq
    have he : i.1 = j.1 := (Prod.mk.inj eq).1
    have ha : axisLabel L R (i.2 a) = axisLabel L R (j.2 a) :=
      congrFun (Prod.mk.inj eq).2 a
    have h₁ := (axis_partition hl hr hn).2.1 _ _ ha
    have h₂ := (axis_partition hl hr hn).2.1 _ _ ha.symm
    unfold Q484.Arch.frequency
    rw [he]
    omega
  · refine ⟨side, ?_⟩
    intro r u
    obtain ⟨inv, err, B, Z, hi, cut, diag, rank, herr, hB⟩ := boxes r u
    exact ⟨inv, err, B, Z, hi, cut, diag, box_rank_decay hs rank hk,
      herr.trans (small r u), hB.trans (price r u)⟩

end Q484.CompareFull
