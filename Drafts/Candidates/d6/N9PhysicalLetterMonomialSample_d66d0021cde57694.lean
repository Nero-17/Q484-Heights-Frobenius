import N9PhysicalDiscSample
namespace Q484.Local
open scoped Classical Fin.CommRing
open Q484.Arch Q484.Smooth Q484.Readout Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 5000000
theorem n9PhysicalLetterMonomialSample : open Q484.Arch Q484.Local Q484.Smooth Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical Fin.CommRing in
∀ {F V W : Type} [Field F] {n N l : ℕ} [NeZero N]
    (K : V → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (J : ℕ) (C₁ precision : ℝ)
    (mark : V → Fin n → ZMod N) (z : ∀ v, Fin n → K v) (hz : ∀ v i, ‖z v i‖ ≤ 1)
    (removed : FullGrid (Fin n) N → Prop)
    (P : W → FullGrid (Fin n) N → (Fin l → ℕ) → F),
    let jets := jetIndices l J
    let idx := globalJetOrder (FullGrid (Fin n) N) l J
    let π := fun v => shiftPerm jets idx (discShear (mark v))
    let raw := fun w => shiftedJet jets idx 1 (fun r j => if removed r then 0 else
      zeroSpecialize (discJet h ((r.1.val : F) / N) ⌈C₁ * precision⌉₊ J (P w r) j))
    let sample := fun v w => (waveShear (π v) (raw w)).map (MvPolynomial.map (algebraMap F (K v)))
    let row := fun w (t : Fin n →₀ ℕ) => (raw w).map (fun p => p.coeff t)
    let weight := fun v (t : Fin n →₀ ℕ) => ∏ i ∈ t.support, z v i ^ t i
    ∃ support : W → Finset (Fin n →₀ ℕ), ∀ (s : Finset W) (v : V) (a : W → K v),
      let S := ∑ w ∈ s, a w • (sample v w).map (eval (z v))
      (∀ p ∈ s.sigma support, ‖a p.1 * weight v p.2‖ ≤ ‖a p.1‖) ∧
      S = ∑ p ∈ s.sigma support, (a p.1 * weight v p.2) •
        (waveShear (π v) (row p.1 p.2)).map (algebraMap F (K v)) := by
  classical
  intro F V W _ n N l _ K _ _ h J C₁ precision mark z hz removed P
  intro jets idx π raw sample row weight
  have hsupport : ∀ w : W, ∃ support : Finset (Fin n →₀ ℕ),
      (∀ v t, ‖weight v t‖ ≤ 1) ∧
      ∀ v, (sample v w).map (eval (z v)) =
        ∑ t ∈ support, weight v t • (waveShear (π v) (row w t)).map (algebraMap F (K v)) := by
    intro w
    exact (n9PhysicalDiscSample K h J C₁ precision mark z hz removed (P w)).2.2
  choose support small expand using hsupport
  refine ⟨support, ?_⟩
  intro s v a S
  constructor
  · intro p _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (small p.1 v p.2)
  · dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [expand w v, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_smul (a w) (weight v t) _).symm
end Q484.Local
