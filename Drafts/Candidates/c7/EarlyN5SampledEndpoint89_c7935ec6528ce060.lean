import Q484.Tensor.SampledScale
import Q484.Scales.Dyadic
import Q484.Scales.CoordinateGrid
namespace Q484.Tensor
open Q484.Smooth Q484.Compression Q484.Stopping Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem earlyN5SampledEndpoint89 (lastBit : ∀ {H n N s r : ℕ} {x ρ R : ℝ}
    (hns : 0 < n*s) (hx : x^3 = R) (hR : 0 < R)
    (hdy : (2:ℝ)^s * R^20 ≤ N)
    (hr : ∀ t : Fin (n*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t)) * (N:ℝ)^(n-1)) +
        (waveIndices x).card * ρ ≤ (r:ℝ)),
    H * ((8 * (1/x) * N + 4 * (2:ℝ)^(s-1)) * (N:ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ (r:ℝ) ∧
    ∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2:ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      2 * R^19 * (u.natAbs:ℝ) ≤ N) {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) {C E T : ℝ}
    (hC : 1 ≤ C) (hT : C+1 < T) (hE : C ≤ E) :
    ∀ᶠ i in atTop,
    let m₂ := seq i
    let N := m₂^k
    let U := auxU k m₂
    let R := smoothR m₂
    let y := gridY m₂
    let s₀ := gridS k m₂
    let m₀ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k
    let J₂ := jetOrder m₂
    let L := (1+⌈(Q484.Scales.X m₂)^3⌉₊)^k
    let n := k*(3*2^k)
    let Z := ⌈(m₂:ℝ)*R^E⌉₊
    let M := 2*⌈(m₂:ℝ)*R^C⌉₊
    let P₀ := (2*U+2*M+1)*U^3
    let T₀ := U+(U/2+Z+1)*n+1
    let bits := P₀+U+(2*U+2*M+T₀+1)+4
    let B₀ := (2:ℝ)^((U/2+Z+1)*n)
    let δ := 1/(2:ℝ)^(P₀+U+2)
    ∀ [NeZero N] {H : ℕ} {I σ η W : Type}
      [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
      [Fintype W] [DecidableEq W] (S : AddSubgroup (η → ZMod N)) [Fintype S]
      (h : η → ℂ), sampledBounds h m₂ k N S → S.index = m₂ →
      Fintype.card η = b → k * Fintype.card η ≤ c →
      ∀ (full : Finset σ), full.card = ⌈(Q484.Scales.X m₂)^3⌉₊^k →
      (fullᶜ).card ≤ L → Fintype.card W ≤ m₂^(c*L) →
      ∀ (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J₂)) ≃ Fin H)
      (e : I ≃ Fin H × (↥full → Fin m₂ × Multiplicative S))
      (coord : Fin m₀ ↪ ↥full × η), 0 < H →
      ∀ (rr : ℕ) (B₁ δ₁ C₀ : ℝ), 1 ≤ B₁ → 0 ≤ δ₁ → 0 ≤ C₀ →
      C₀ ≤ (2:ℝ)^((m₂:ℝ)*R^E) → B₁ ≤ (2:ℝ)^((m₂:ℝ)*R^C) →
      δ₁ ≤ (2:ℝ)^(-(m₂:ℝ)*R^T) → (rr:ℝ)/Fintype.card I ≤ (R^18)⁻¹ →
      let ρ := (Fintype.card I:ℝ)/R^10
      let r := coordinateRank H m₀ N s₀ y ρ
      let X := (RetainedBox full m₂ J₂ × (↥full → Multiplicative S)) × W
      let loss := fun u : ℤ =>
          H * (Fintype.card (Fin m₀ → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m₂ × Multiplicative S) - Fintype.card (Fin m₀ → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m₂))) + k * (3 * 2^k) * rr * N
      1 ≤ max 1 C₀ ∧ C₀ ≤ max 1 C₀ ∧
      H*((8*(1/y)*N+4*(2:ℝ)^(s₀-1))*(N:ℝ)^(m₀-1)) +
        (waveIndices y).card * ρ ≤ (r:ℝ) ∧
      ((waveIndices y).card:ℝ) * (δ + (2/(2:ℝ)^bits)*(((Fintype.card I:ℝ)*max 1 C₀+1)^n)) ≤ 1/2^(P₀+1) ∧
      ((waveIndices y).card:ℝ) * (δ+(((Fintype.card I:ℝ)*max 1 C₀+1)^n)) ≤ 2^T₀ ∧
      0 < m₂ ∧
      (∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → u.natAbs < m₂^k) ∧
      (Fintype.card I:ℝ)^n * (n+1:ℕ) * (B₁+δ₁)^n * δ₁ ≤ δ ∧
      (N:ℝ)^m₀ * Real.exp (((k:ℝ)+6)*m₂*Real.log m₂) ^ Fintype.card (↥full) ≤ 2^M ∧
      ((waveIndices y).card:ℝ) * (δ + (2/(2:ℝ)^bits)*B₀) ≤ 1/2^(P₀+1) ∧
      ((waveIndices y).card:ℝ) * (δ+B₀) ≤ 2^T₀ ∧
      (∀ t : Fin (m₀*s₀) × Bool, H*((8*(1/y)*N+4*(2:ℝ)^(waveBit t))*(N:ℝ)^(m₀-1)) +
          (waveIndices y).card * ρ ≤ r) ∧
      r ≤ 2^U ∧ P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits ∧
      Fintype.card I ≤ 2^(U/2) ∧ m₀*s₀+1 ≤ U ∧ 1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧
      (2*U+2*M+1)*U^3 ≤ P₀ ∧ 0 ≤ y ∧ (U:ℝ)^1203 ≤ y^3 ∧
      ((Fintype.card I:ℝ)*max 1 C₀+1)^n ≤ B₀ ∧
      (∀ t : Fin (m₀*s₀) × Bool, ∀ u : ℤ, |u| ≤ (2:ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → (loss u:ℝ) ≤ ρ*N) ∧
      r ≤ Fintype.card I / (8*U^500) ∧
      (bits:ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((U+U*(m₀*s₀+1)+(M+1)*2+(3*U+2*M+T₀+4)*(m₀*s₀)+1:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧
      ((3*U+2*M+2*T₀+5:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1) ∧ (waveIndices y).card ≤ 2^U := by
  have hk' : 0 < k := by omega
  filter_upwards [sampledScale scale hk hb c hC hT hE, scale.grid_dyadic hk',
    scale.coordinate_grid hk' hb] with i hscale hdy hgrid
  intro m₂ N U R y s₀ m₀ J₂ L n Z M P₀ T₀ bits B₀ δ nz H I σ η W _ _ _ _ _ _ _ _
  intro S _ h hs hi hη hκ full hf hrest hW₂ idx e coord hH rr B₁ δ₁ C₀ hB₁ hδ₁ hC₀
  intro hlevel hbase hround budget ρ r X loss
  have hR : 0 < R := smoothR_pos m₂
  have hmax : max 1 C₀ ≤ (2:ℝ)^((m₂:ℝ)*R^E) :=
    max_le (Real.one_le_rpow (by norm_num) (by positivity)) hlevel
  have allBounds := hscale S h hs hi hη hκ full hf hrest hW₂ idx e coord hH rr B₁ δ₁
    (max 1 C₀) hB₁ hδ₁ (hC₀.trans (le_max_right _ _)) hmax hbase hround budget
  obtain ⟨_,_,_,_,hsmall,hsize,hrank,_,_,_,_,_,_,_,_,_,hB₀,_⟩ := id allBounds
  have hns : 0 < m₀*s₀ := hgrid.2.2.2.2.2.2.1
  have hlast := (lastBit (H := H) (N := N) (x := y) (ρ := ρ) (r := r)
    hns (gridY_cube m₂) hR (by simpa only [N, Nat.cast_pow] using hdy.2) hrank).1
  refine ⟨le_max_left _ _, le_max_right _ _, hlast, ?_, ?_, allBounds⟩
  · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hB₀ (by positivity))) (by positivity)).trans hsmall
  · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hB₀) (by positivity)).trans hsize
end Q484.Tensor
