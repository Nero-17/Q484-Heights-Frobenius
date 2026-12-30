import EarlyN5SliceExpand69
import EarlyN5SliceOrder68
import EarlyN5ChoiceTransport70
import EarlyN5SliceTotal71
import EarlyN5SampleMain76
import EarlyN5SampleFrob78
import Q484.Smooth.WaveTransfer

namespace Q484.Smooth
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem earlyN5CanonicalFrob81 {K I E L : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {m s : ℕ} (σ : K →+* ℂ) (x : ℝ)
    (digits : Fin (m*s) × Bool → ℤ → List L) (Z : Bool → L → Matrix I I K)
    (v : Fin (m*s) × Bool → ℕ → K) (C : Fin (m*s) × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K)
    (k : ℕ) (M loss error : ℝ) (hk : 1 ≤ k) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ t a, a ∈ waveIndices x →
      (digits t ((2 : ℤ)^(waveBit t) * kernelFreq ⌊x^3/2⌋₊ a)).length ≤ k)
    (hu : ∀ b l, ‖(Z b l).map σ‖ ≤ M)
    (hd : ∀ l, ‖(Z false l).map σ - (Z true l).map σ‖ ≤ loss * error)
    (hc : ∀ t, ‖(C t).map σ‖ ≤ M)
    (hw : ∀ t a, a ∈ waveIndices x → ‖σ (v t a)‖ ≤ 2) :
    let n := ⌊x^3/2⌋₊
    let A := fun b (t : Fin (m*s) × Bool) => ∑ a ∈ waveIndices x,
      v t a • ((digits t ((2 : ℤ)^(waveBit t) * kernelFreq n a)).map (Z b)).prod
    Real.sqrt (∑ a, ‖σ (sliceK (A false + C) word out input a) -
      σ (sliceK (A true + C) word out input a)‖ ^ 2) ≤
      Real.sqrt (↑(2^(m*s) * (Fintype.card E * Fintype.card E) : ℕ) : ℝ) *
        ((↑((2*n+1+1)^(m*s) : ℕ) : ℝ) * (‖out.map σ‖ *
          ((((m*s : ℕ) : ℝ)*(2*M^k)^(m*s)*(2*((k : ℝ)*M^k*loss)))*error) * ‖input.map σ‖)) := by
  classical
  intro n A
  let r := fun i : Fin (m*s) => waveBit (m := m) (s := s) (i,false)
  let letter := fun b l => (Z b l).map σ
  let weight := fun i bit a => σ (v (i,bit) a)
  let correction := fun i bit => (C (i,bit)).map σ
  have h := Q484.Compression.earlyN5SampleFrob78 (n := n) r digits letter weight correction
    (out.map σ) (input.map σ) k M loss error hk hm hl he
    (fun i bit => hlen (i,bit)) hu hd (fun i bit => hc (i,bit)) (fun i bit => hw (i,bit))
  refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) h
  apply Finset.sum_congr rfl
  rintro ⟨z,i,j⟩ _
  have eqn (b : Bool) :=
    (earlyN5SampleMain76 (n := n) σ r digits Z v C out input z b i j).trans
      (earlyN5SliceTotal71 @earlyN5SliceExpand69 @earlyN5SliceOrder68
        Q484.Compression.earlyN5ChoiceTransport70 (n := n) r (fun a => digits (a,z a))
        letter weight correction (out.map σ) (input.map σ) z b i j)
  exact congrArg (fun y : ℂ => ‖y‖ ^ 2) (congrArg₂ (fun u w : ℂ => u - w) (eqn false) (eqn true))

end Q484.Smooth
