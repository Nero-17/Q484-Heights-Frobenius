import Q484.PositiveSection.LetterTensorUniform
open Q484.MovingCompare Q484.Smooth
open scoped NumberField

set_option maxHeartbeats 1600000 in
theorem Q484.Quant.n15BinaryCorrectedNodeLetters :
open Q484.MovingCompare Q484.Smooth in
open scoped NumberField in
∀ {K X T Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype T] [Nonempty T] {k m : ℕ} (hk : 0 < k)
    (Z : Ξ → Matrix X X K) (corr : Matrix X X K)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {w W : ℝ} (hw : 2 * w ≤ W)
    (words : ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x (fun a => Z a * corr) digits w ((2 : ℝ)^w))),
    ∃ J : Ideal (𝓞 K), ∃ size : ℝ, J ≠ ⊥ ∧ 0 ≤ size ∧
      (∀ t (v : Fin k → ℤ), (∀ j, (v j).natAbs ≤ m) → ∀ i j,
        IdealClears J ((Z (encode t (.inl v)) * corr) i j)) ∧
      (∀ t (l : Finset (Fin k)) i j, IdealClears J ((Z (encode t (.inr l)) * corr) i j)) ∧
      (∀ t (v : Fin k → ℤ), (∀ j, (v j).natAbs ≤ m) → ∀ (σ : K →+* ℂ) i j,
        ‖σ ((Z (encode t (.inl v)) * corr) i j)‖ ≤ size) ∧
      (∀ t (l : Finset (Fin k)) (σ : K →+* ℂ) i j,
        ‖σ ((Z (encode t (.inr l)) * corr) i j)‖ ≤ size) ∧
      ((k * (3 * 2^k) : ℕ) : ℝ) * (normalizedLogNorm J + normalizedLogNorm J) ≤ W * Real.log 2 ∧
      size ≤ (2 : ℝ)^w := by
  classical
  intro K X T Ξ _ _ _ _ _ _ _ k m hk Z corr encode w W hw words
  let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let S := T × ((Fin k → ↥I) ⊕ Finset (Fin k))
  letI : Nonempty S := ⟨(Classical.arbitrary T, Sum.inr ∅)⟩
  let f : S → Ξ := fun s => encode s.1 (Sum.map (fun v j => (v j).val) id s.2)
  have hwords : ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List S),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x (fun a => Z (f a) * corr) digits w ((2:ℝ)^w)) := by
    intro n l x digits hlen
    obtain ⟨b⟩ := words (n := n) (l := l) x (fun t y => (digits t y).map f)
      (by intro t y; simpa using hlen t y)
    refine ⟨⟨b.J,b.hJ,b.length,b.size,b.hsize,?_,?_,?_,b.hB,b.hJlog⟩⟩
    · intro t y hy
      simpa only [List.length_map] using b.hlen t y hy
    · intro t y hy z hz
      exact b.hden t y hy (f z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    · intro t y hy z hz
      exact b.hall t y hy (f z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨J,size,hJ,hs,hd,ha,hb,hn⟩ :=
    Q484.PositiveSection.letterTensorUniform (fun s : S => Z (f s) * corr) hk hwords
  have liftV (v : Fin k → ℤ) (hv : ∀ j, (v j).natAbs ≤ m) : ∀ j, v j ∈ I := by
    intro j
    apply Finset.mem_Icc.mpr
    have hj := hv j
    omega
  refine ⟨J,size,hJ,hs,?_,?_,?_,?_,?_,?_⟩
  · intro t v hv
    exact hd (t, Sum.inl (fun j => ⟨v j,liftV v hv j⟩))
  · intro t l
    exact hd (t, Sum.inr l)
  · intro t v hv
    exact ha (t, Sum.inl (fun j => ⟨v j,liftV v hv j⟩))
  · intro t l
    exact ha (t, Sum.inr l)
  · rw [mul_add]
    have h := mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith
  · have hc : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
    have hbase : 1 ≤ (Fintype.card X : ℝ) * size + 1 := by
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hs)
    have hp : 1 ≤ k * (3 * 2^k) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hh := pow_le_pow_right₀ hbase hp
    rw [pow_one] at hh
    exact (le_trans (le_mul_of_one_le_left hs hc) (le_add_of_nonneg_right zero_le_one)).trans (hh.trans hb)
