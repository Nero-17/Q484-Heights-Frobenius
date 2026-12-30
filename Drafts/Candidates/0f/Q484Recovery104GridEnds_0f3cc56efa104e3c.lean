import Q484Recovery104GridReverse
import Q484.Smooth.RoundMatrix

namespace Q484.Compression
open Q484.Smooth
open scoped NumberField

theorem recovery104GridEnds {H m N : ℕ} [NeZero N] {Y F I K : Type}
    [Fintype I] [DecidableEq I] [Fintype Y] [Fintype F] [DecidableEq F]
    [Field K] [NumberField K] (s bits : ℕ)
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) {B : ℝ}
    (hda : D * A = 1) (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ i j, ‖D i j‖ ≤ B)
    (ι : K →+* ℂ) (ii : K) (hii : ι ii = Complex.I) (x : ℝ) :
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    let out := coordOut (gridEmbed N s m H) * R
    let input := L * coordIn (gridEmbed N s m H)
    let cap := (N : ℝ)^m * B
    let err := 2 / (2 : ℝ)^bits
    (∀ p, slice (fun t => L * Matrix.diagonal (gridValue N s m H x t) * R)
      (fun z : sliceWords m s => List.ofFn (fun j : Fin (m*s) => (j.rev,z j.rev)))
      out input p = slice (testStation N s m H x) word 1 1 p) ∧
    (∀ a i, ‖out a i‖ ≤ cap) ∧ (∀ i a, ‖input i a‖ ≤ cap) ∧
    ∃ (U : Matrix (sliceEndpoint H m N s) I K) (V : Matrix I (sliceEndpoint H m N s) K)
      (J : Ideal (𝓞 K)), J = Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)} ∧ J ≠ ⊥ ∧
      normalizedLogNorm J = (bits : ℝ) * Real.log 2 ∧
      (∀ a i, IdealClears J (U a i) ∧ ‖(U.map ι) a i - out a i‖ ≤ err) ∧
      (∀ i a, IdealClears J (V i a) ∧ ‖(V.map ι) i a - input i a‖ ≤ err) ∧
      (∀ τ : K →+* ℂ, ((U * V).map τ).rank ≤ Fintype.card I) ∧
      ∀ a b, ‖(out * input) a b - ι ((U * V) a b)‖ ≤
        (Fintype.card I : ℝ) * (cap * err + err * (cap + err)) := by
  intro L R out input cap err
  obtain ⟨_, hl, hr⟩ := full_grid_basis e f A D hda ha hd
  have ho (a i) : ‖out a i‖ ≤ cap := by
    unfold out
    rw [Matrix.mul_apply, Finset.sum_eq_single (gridEmbed N s m H a)]
    · simpa only [coordOut, Matrix.of_apply, if_true, one_mul] using hr (gridEmbed N s m H a) i
    · intro j _ hj
      simp [coordOut, hj]
    · simp
  have hin (i a) : ‖input i a‖ ≤ cap := by
    unfold input
    rw [Matrix.mul_apply, Finset.sum_eq_single (gridEmbed N s m H a)]
    · simpa only [coordIn, Matrix.of_apply, if_true, mul_one] using hl i (gridEmbed N s m H a)
    · intro j _ hj
      simp [coordIn, hj]
    · simp
  obtain ⟨U,V,J,hJ,hne,hn,hu,hv,hτ,hprod⟩ :=
    gaussianDyadicRoundMatrix ι ii hii bits out input ho hin
  refine ⟨recovery104GridReverse (s := s) e f A D hda ha hd x, ho, hin,
    U,V,J,hJ,hne,hn,?_,?_,hτ,hprod⟩
  · intro a i
    rw [norm_sub_rev]
    exact hu a i
  · intro i a
    rw [norm_sub_rev]
    exact hv i a

end Q484.Compression
