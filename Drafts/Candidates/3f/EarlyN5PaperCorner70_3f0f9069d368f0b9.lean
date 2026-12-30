import Q484.Scales.Dyadic
import EarlyN5StationPath57

namespace Q484.Compression
open Filter
open scoped Matrix.Norms.L2Operator
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem earlyN5PaperCorner70 (grid : ∀ {seq deg : ℕ → ℕ} (scale : Q484.Scales.PaperScale seq deg)
    (k : ℕ) (hk : 0 < k),
    ∀ᶠ j in atTop,
      let m := seq j
      let s := Q484.Scales.gridS k m
      let n := ⌊Q484.Scales.smoothR m / 2⌋₊
      0 < m ∧ 1 ≤ k * (3 * 2^k) ∧
      s = Nat.log 2 ⌊((m^k : ℕ) : ℝ) / Q484.Scales.smoothR m ^ 20⌋₊ ∧
      (∀ b : ℕ, Nonempty (Fin (b*s) × Bool) ↔
        0 < b ∧ 2 * Q484.Scales.smoothR m ^ 20 ≤ (m : ℝ)^k) ∧
      ∀ b : ℕ, ∃ d : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
        ∀ (L : Type) (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L),
          let r := fun i : Fin (b*s) × Bool => ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val
          let digitsOf := fun (i : Fin (b*s) × Bool) (v : ℤ) =>
            (Q484.Smooth.digitLetters m (d i (v / (2 : ℤ)^(r i) + n).toNat)).map (encode i)
          (∀ i, ∀ a ∈ Finset.range (2*n+1),
            digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a) =
              (Q484.Smooth.digitLetters m (d i a)).map (encode i)) ∧
          (∀ i, ∀ a ∈ Finset.range (2*n+1),
            (digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).length ≤ k * (3 * 2^k)))
    (corner : ∀ (m k N b s l n : ℕ)
    (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    {O H F L : Type} [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H]
    (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L)
    (d : Fin (b*s) × Bool → ℕ → Fin k → ℤ)
    (digitsOf : Fin (b*s) × Bool → ℤ → List L)
    (f : (Fin k → Fin N) ↪ F) (out : Matrix O F ℂ) (input : Matrix F H ℂ)
    (B : ℝ) (hb : 0 ≤ B)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (ho : ∀ i x, ‖out i x‖ ≤ B) (hi : ∀ x j, ‖input x j‖ ≤ B)
    (hfreq : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      digitsOf i ((2 : ℤ)^(((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val) *
        Q484.Smooth.kernelFreq n a) = (Q484.Smooth.digitLetters m (d i a)).map (encode i))
    (K : ℕ) (M loss error : ℝ) (hk : 1 ≤ K) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hlen : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      (digitsOf i ((2 : ℤ)^(((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val) *
        Q484.Smooth.kernelFreq n a)).length ≤ K)
    (hu : ∀ side j, ‖letter side j‖ ≤ M)
    (hletter : ∀ j, ‖letter false j - letter true j‖ ≤ loss * error)
    (hc : ∀ side i, ‖correction side i‖ ≤ M)
    (hcd : ∀ i, ‖correction false i - correction true i‖ ≤ loss * error),
    let t := fun j : Fin l => (index j, z j)
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let p := List.ofFn (fun j : Fin l => j.rev)
    let paths := fun (w : Fin l → ℕ → List L) (side : Bool)
        (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction side (p.get j)) (fun a =>
          ((w (p.get j) a.val).map (letter side)).prod))).prod
    let sampled := fun (j : Fin l) (a : ℕ) =>
      digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)
    let encoded := fun (j : Fin l) (a : ℕ) =>
      (Q484.Smooth.digitLetters m (d (t j) a)).map (encode (t j))
    let weight := fun (i : Fin l) (a : ℕ) =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
    let block := fun (side : Bool) (i : Fin l) =>
      correction side i + ∑ a ∈ Finset.range (2*n+1),
        weight i a • ((sampled i a).map (letter side)).prod
    let total := fun side => (p.map (block side)).prod
    (Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          ∑ j, ‖paths encoded false j - paths encoded true j‖)) →
    Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          (((↑((2*n+1+1)^l : ℕ) : ℝ) *
            (((l : ℝ) * (M^K)^l * ((K : ℝ) * M^K * loss)) * error)))))
    {seq deg : ℕ → ℕ} (scale : Q484.Scales.PaperScale seq deg)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^k
      let s := Q484.Scales.gridS k m
      let n := ⌊Q484.Scales.smoothR m / 2⌋₊
      let K := k * (3 * 2^k)
      0 < m ∧ 1 ≤ K ∧
      ∀ b : ℕ, ∃ d : Fin (b*s) × Bool → ℕ → Fin k → ℤ,
        ∀ (L : Type) (encode : Fin (b*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → L),
          let r₀ := fun i : Fin (b*s) × Bool => ((finProdFinEquiv (m := b) (n := s)).symm i.1).2.val
          let digitsOf := fun (i : Fin (b*s) × Bool) (v : ℤ) =>
            (Q484.Smooth.digitLetters m (d i (v / (2 : ℤ)^(r₀ i) + n).toNat)).map (encode i)
          ∀ (l : ℕ) (index : Fin l → Fin (b*s)) (z : Fin l → Bool)
    {O H F : Type} [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H]
    (f : (Fin k → Fin N) ↪ F) (out : Matrix O F ℂ) (input : Matrix F H ℂ)
    (B : ℝ) (hb : 0 ≤ B)
    (letter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (correction : Bool → Fin l → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (ho : ∀ i x, ‖out i x‖ ≤ B) (hi : ∀ x j, ‖input x j‖ ≤ B)
    (M loss error : ℝ) (hm : 1 ≤ M) (hl : 0 ≤ loss) (he : 0 ≤ error)
    (hu : ∀ side j, ‖letter side j‖ ≤ M)
    (hletter : ∀ j, ‖letter false j - letter true j‖ ≤ loss * error)
    (hc : ∀ side i, ‖correction side i‖ ≤ M)
    (hcd : ∀ i, ‖correction false i - correction true i‖ ≤ loss * error),
    let t := fun j : Fin l => (index j, z j)
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let p := List.ofFn (fun j : Fin l => j.rev)
    let paths := fun (w : Fin l → ℕ → List L) (side : Bool)
        (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction side (p.get j)) (fun a =>
          ((w (p.get j) a.val).map (letter side)).prod))).prod
    let sampled := fun (j : Fin l) (a : ℕ) =>
      digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)
    let encoded := fun (j : Fin l) (a : ℕ) =>
      (Q484.Smooth.digitLetters m (d (t j) a)).map (encode (t j))
    let weight := fun (i : Fin l) (a : ℕ) =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (z i)
    let block := fun (side : Bool) (i : Fin l) =>
      correction side i + ∑ a ∈ Finset.range (2*n+1),
        weight i a • ((sampled i a).map (letter side)).prod
    let total := fun side => (p.map (block side)).prod
    (Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          ∑ j, ‖paths encoded false j - paths encoded true j‖)) →
    Real.sqrt (∑ e : O × H,
      ‖(out.submatrix id f * total false * input.submatrix f id) e.1 e.2 -
        (out.submatrix id f * total true * input.submatrix f id) e.1 e.2‖ ^ 2) ≤
      Real.sqrt ((Fintype.card O : ℝ) * Fintype.card H) *
        ((((Fintype.card O : ℝ) + Fintype.card H) * (N : ℝ)^k * B^2) *
          (((↑((2*n+1+1)^l : ℕ) : ℝ) *
            (((l : ℝ) * (M^K)^l * ((K : ℝ) * M^K * loss)) * error)))) := by
  filter_upwards [grid scale k hk] with j hj
  intro m N s n K
  refine ⟨hj.1, hj.2.1, ?_⟩
  intro b
  obtain ⟨d, hd⟩ := hj.2.2.2.2 b
  refine ⟨d, ?_⟩
  intro L encode r₀ digitsOf l index z O H F _ _ _ _ f out input B hb letter correction
  intro ho hi M loss error hm hl he hu hletter hc hcd
  exact corner m k N b s l n index z encode d digitsOf f out input B hb letter correction
    ho hi (hd L encode).1 K M loss error hj.2.1 hm hl he (hd L encode).2 hu hletter hc hcd

end Q484.Compression
