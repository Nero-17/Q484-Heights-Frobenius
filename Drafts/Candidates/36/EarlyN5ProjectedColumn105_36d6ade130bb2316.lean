import EarlyN5CorrectedColumn102
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5ProjectedColumn105
    {k d m slots J N : ℕ} [NeZero N] {β G K Y : Type}
    [Field K] [CharZero K] [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    (e : Fin slots ≃ Fin k × β × Fin d) (pick : Fin k → β × Fin d)
    (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m)
    (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (r : Fin k × β) (ix : JetIndex d J × G ≃ Y) (Z₀ proj : Matrix Y Y K)
    (L₀ E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hleft : (Z₀.submatrix ix ix).map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L₀ + E) :
    let U := simplexSampleU τ (χ r) J (M r.1) (q r)
    let V := simplexSampleD τ (χ r) J (D r.1) (q r)
    let L := L₀ - ((Z₀ * (1-proj)).submatrix ix ix).map τ
    let left := Z₀.submatrix ix ix * proj.submatrix ix ix
    let b := activeShift (activeEmbedding e pick) z
    (Z₀ * (1-proj)).rank ≤ (1-proj).rank ∧
    left.map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L + E ∧
    ∀ (w : Fin k × β → JetIndex d J) (x : Fin slots → Fin N), x ∉ crossingRows N (-b) →
      let f := jetBoxEquiv q hq e J (w,x) r
      let g := jetBoxEquiv q hq e J (w,shiftLetters N (-b) x) r
      ∀ i, (V * (left.map τ - E) * U) i f =
        (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) i g + (V * L * U) i f := by
  intro U V L left b
  have hp : left.map τ = frequencyIdeal τ χ q hq (fun a => M a.1) J r
      (activeFrequency (m := m) e pick z r) + L + E := by
    have eq : left.map τ = (Z₀.submatrix ix ix).map τ - ((Z₀ * (1-proj)).submatrix ix ix).map τ := by
      unfold left
      rw [Matrix.submatrix_mul_equiv, Matrix.mul_sub, Matrix.mul_one]
      ext i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply, map_sub]
      abel
    rw [eq,hleft]
    unfold L
    abel
  refine ⟨Matrix.rank_mul_le_right _ _, hp, ?_⟩
  intro w x hx f g i
  exact (earlyN5CorrectedColumn102 e pick z hz τ χ q hq hχ hqmul hχmul M D hDM
    r left L E hp).2 f g
      (fun j => congrFun (globalShiftInside q hq e b w x hx) (r.1,r.2,j)) i
end Q484.CompareFull
