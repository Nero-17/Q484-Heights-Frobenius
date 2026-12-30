import Q484.Smooth.GridFromTerms
import EarlyN5GridCorrection71
import EarlyN5FullCorrection75
namespace Q484.Smooth
open scoped NumberField Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000 in
theorem earlyN5CanonicalWitness80 {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (N s m H : ℕ) [Nonempty (sliceData H m N s)] (x : ℝ)
    (L : Matrix I (testGrid H m N) ℂ) (R : Matrix (testGrid H m N) I ℂ)
    (q : Finset J) (w : Fin (m*s) × Bool → J → ℂ)
    (D : Fin (m*s) × Bool → J → Matrix I I ℂ)
    (A : Fin (m*s) × Bool → J → Matrix I I K)
    {δ B : ℝ} {U M P r T : ℕ} (hRL : R * L = 1)
    (hl : ∀ j k, ‖L j k‖ ≤ 2^M) (hr : ∀ j k, ‖R j k‖ ≤ 2^M)
    (hw : ∀ t k, ‖w t k‖ ≤ 1)
    (he : ∀ t k, k ∈ q → ∀ i j, ‖D t k i j - σ (A t k i j)‖ ≤ δ)
    (ha : ∀ t k, k ∈ q → ∀ i j, ‖σ (A t k i j)‖ ≤ B)
    (hsmall : (q.card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hrank : ∀ t, (L * Matrix.diagonal (gridValue N s m H x t) * R -
      ∑ k ∈ q, w t k • D t k).rank ≤ r)
    (hD : ∀ t i j, ‖(∑ k ∈ q, w t k • D t k) i j‖ ≤ 2^T)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) :
    ∃ v : Fin (m*s) × Bool → J → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (v t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
      (∀ t j l, ‖σ (C t j l) - (L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ a ∈ q, w t a • D t a) j l‖ ≤ 1 / (2:ℝ)^(P+1)) ∧
      (∀ i b, ‖(C (i,b)).map σ‖ ≤ (2 : ℝ)^(U/2+((2*U+2*M+T+1)+1))) ∧
      (∀ t, ‖(C t).map σ - (L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ a ∈ q, w t a • D t a)‖ ≤ (Fintype.card I:ℝ)*(1/(2:ℝ)^(P+1))) ∧
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      Real.sqrt (∑ a, ‖σ (sliceK ((fun t => ∑ k ∈ q, v t k • A t k) + C) word out input a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) := by
  obtain ⟨v,hv,hv',herr⟩ := weighted_station_round σ ii hii bits q w D A hw he ha
  let main := fun t => ∑ a ∈ q, w t a • D t a
  let arith := fun t => ∑ a ∈ q, v t a • A t a
  have hX : Fintype.card (testGrid H m N) ≤ 2^U :=
    (gridCard L R hRL).trans (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨hprod,hsingle,_⟩ := round_precision hrd
    (by positivity : (0:ℝ) ≤ 2^(2*U+2*M+T+1)) (le_refl _) hbits
  have hsize := fun t => residual_entry_bound L (gridValue N s m H x t) R (main t)
    hX hl (gridValue_bound N s m H (tail_scale hu hx hx').1 t) hr (hD t)
  have half : 1 / (2:ℝ)^(P+1) + 1 / 2^(P+1) ≤ 1 / 2^P := by
    rw [pow_succ]
    exact le_of_eq (by ring)
  let f : (Fin 1 → Fin 0) ↪ I := ⟨fun a => Fin.elim0 (a 0), by intro a; exact Fin.elim0 (a 0)⟩
  obtain ⟨C,⟨hc,_,_⟩,rest⟩ := earlyN5GridCorrection71
    (T := 2*U+2*M+T+1) (P := P) (δ := 1/(2:ℝ)^(P+1)) (ε := 1/(2:ℝ)^(P+1))
    σ ii hii bits N s m H x L R main arith hRL hl hr (fun t i j => (herr t i j).trans hsmall)
    hrank hsize hprod hd hn (by positivity) (by positivity) half
    (hsingle.trans (le_add_of_nonneg_right (by positivity))) hu hm hp f le_rfl le_rfl hx hx'
  have full := Q484.Compression.earlyN5FullCorrection75 (P:=P) (T:=2*U+2*M+T+1) (U:=U)
    σ C (fun t => L * Matrix.diagonal (gridValue N s m H x t) * R - main t) hd hsize hc
  exact ⟨v,hv,hv',C,hc,full.1,full.2,rest⟩
end Q484.Smooth
