import EarlyN5FirstAbsorb57

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5SectionEndpoint66 {k N s n d₀ : ℕ} {Y F L : Type} [Fintype Y] [DecidableEq Y]
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (B p₀ R₀ a₀ : ℝ) (hb : 0 ≤ B) (hP : 0 ≤ p₀) (hR : 2 ≤ R₀)
    (hB : B ≤ (2 : ℝ) ^ (p₀ * R₀ ^ a₀))
    (ha : ‖A.submatrix id f‖ ≤ B) (hd : ‖D.submatrix f id‖ ≤ B)
    (row col : ((Fin s → Bool) × Fin d₀) → Y)
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (loss error a : ℝ) (hl : 0 ≤ loss) (herr : 0 ≤ error) :
    B^2 ≤ (2 : ℝ) ^ (p₀ * R₀ ^ (a₀ + 1)) ∧
    let p := List.ofFn (fun j : Fin s => j.rev)
    let paths := fun (z : Fin s → Bool) (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun t => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction b (p.get j)) (fun t =>
          ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n t.val)).map
            (letter b)).prod))).prod
    let I := (Fin s → Bool) × Fin d₀
    let total := Real.sqrt (∑ z : Fin s → Bool, ∑ e : I × I,
      ‖(A.submatrix id f * (∑ j, paths z false j) * D.submatrix f id) (row e.1) (col e.2) -
        (A.submatrix id f * (∑ j, paths z true j) * D.submatrix f id) (row e.1) (col e.2)‖ ^ 2)
    (∀ z j, ‖paths z false j - paths z true j‖ ≤ loss * error) →
    Real.sqrt (↑(2^s : ℕ) : ℝ) * (Real.sqrt (↑((2^s*d₀)*(2^s*d₀) : ℕ) : ℝ) *
      (((Fintype.card Y : ℝ) * (N : ℝ)^k * B^2) * ((↑((2*n+1+1)^s : ℕ) : ℝ) * loss))) ≤ (2 : ℝ)^a →
    total ≤ (2 : ℝ)^a * error ∧
    ∀ P R distance perturbation : ℝ, 0 ≤ P → 2 ≤ R → a + 2 ≤ P →
      distance ≤ (2 : ℝ)^(-2*P) → perturbation ≤ (2 : ℝ)^(-2*P) →
      error ≤ distance + perturbation + (2 : ℝ)^(-(P*R)) → total ≤ (2 : ℝ)^(-P) := by
  classical
  constructor
  · calc
      B^2 ≤ ((2 : ℝ) ^ (p₀ * R₀ ^ a₀))^2 := pow_le_pow_left₀ hb hB 2
      _ ≤ _ := by
        rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hr0 : 0 < R₀ := by linarith
        rw [Real.rpow_add hr0, Real.rpow_one]
        have hs := mul_le_mul_of_nonneg_left hR (show 0 ≤ p₀ * R₀ ^ a₀ by positivity)
        linarith
  · have entry {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
        (M : Matrix U V ℂ) (i : U) (j : V) : ‖M i j‖ ≤ ‖M‖ := by
      let x : EuclideanSpace ℂ V := WithLp.toLp 2 (Pi.single j (1 : ℂ))
      have hh := (PiLp.norm_apply_le ((EuclideanSpace.equiv U ℂ).symm
        (M.mulVec x)) i).trans (M.l2_opNorm_mulVec x)
      change ‖(M.mulVec (Pi.single j (1 : ℂ))) i‖ ≤ ‖M‖ * ‖x‖ at hh
      rw [Matrix.mulVec_single_one] at hh
      simpa [x] using hh
    exact earlyN5FirstAbsorb57 (n := n) (Function.Embedding.refl (Fin k → Fin N))
      (A.submatrix id f) (D.submatrix f id) B hb
      (fun i j => (entry (A.submatrix id f) i j).trans ha)
      (fun j i => (entry (D.submatrix f id) j i).trans hd)
      row col r digitsOf letter correction loss error a hl herr

end Q484.Compression
