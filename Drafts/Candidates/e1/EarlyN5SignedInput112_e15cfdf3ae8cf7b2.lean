import EarlyN5AutoFamily109
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners Q484.Mixed
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5SignedInput112
    {k d m slots J : ℕ} [NeZero (m^k)] {β K Y I : Type}
    [Field K] [NumberField K] [Fintype β] [DecidableEq β] [Fintype Y] [DecidableEq Y]
    (e : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
    (hroot : ζ ^ (m^k) = 1)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (ix : JetIndex d J × (Multiplicative (Fin d → ZMod (m^k))) ≃ Y) (Z : Fin k × β → BoundedFrequency d m → Matrix Y Y K) (proj : Matrix Y Y K)
    (x C ε : ℝ) (hx : 8 ≤ x) (hc : 2^22*C ≤ x)
    (hk : 2 ≤ k) (hdim : 0 < d) (hm : 0 < m)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m) ≤ m^k) (bad : ℕ)
    (hb : ((bad + (1-proj).rank : ℕ) : ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))))
    {S : Type} [Fintype S] [DecidableEq S] (full : Finset S) (height : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → S → K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod (m^k)) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (hleft : ∀ (r : Fin k × β) (u : BoundedFrequency d m), ∃ L₀ E : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
      ((Z r u).submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r u + L₀ + E ∧
      L₀.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ char : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Kˣ, Function.Injective char ∧
    (∀ a c, char (a*c) = char a * char c) ∧
    (∀ a y, (char a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
    ∃ L₀ E : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
    (∀ r u, ((Z r u).submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r u + L₀ r u + E r u ∧
      (L₀ r u).rank ≤ bad ∧ ∀ i j, ‖E r u i j‖ ≤ ε) ∧
    let q : Fin k × β → (Multiplicative (Fin d → ZMod (m^k))) → Fin d → ZMod (m^k) := divisionQ
    let hq : ∀ a, Function.Bijective (q a) := divisionQ_bijective
    let left := fun a w => (Z a w).submatrix ix ix * proj.submatrix ix ix
    let right := jetRight (fun _ => char) q full height J v ζ P m
    let raw := rawLetters (RetainedBox full m height) (Subtype P) e pick left right
    (∀ (t : I) (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      raw (t,.inl z) = globalBlocks (fun _ : Subtype P =>
        globalShiftJointField (RetainedBox full m height) (jointFactors e (pick t) left z)) ∧
      ∀ r : Fin k × β,
        let u := activeFrequency (m := m) e (pick t) z r
        let L := if r.2 = (pick t r.1).1 then
          L₀ r u - (((Z r u) * (1-proj)).submatrix ix ix).map σ₀.toRingHom else 0
        let E₁ := if r.2 = (pick t r.1).1 then E r u else 0
        (jointFactors e (pick t) left z r).map σ₀.toRingHom =
          globalShiftIdeal σ₀.toRingHom J (fun _ => char) q hq (fun a => M a.1) e
            (activeShift (activeEmbedding e (pick t)) z) r + L + E₁ ∧
        L.rank ≤ bad + (1-proj).rank ∧ ∀ i j, ‖E₁ i j‖ ≤ ε) ∧
    ∀ t (s : Finset (Fin k)), let a := -((-1:ℤ)^(k-s.card))
      raw (t,.inr s) = globalBlocks (fun y : Subtype P =>
        globalJet full m height J (fun i j => (a:K) * v i j) (fun _ => char) (ζ ^ a) q y.val) := by
  have hr : 2 ≤ ⌈x⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ x by linarith).trans (Nat.le_ceil x)
  have hsize : ⌈x⌉₊^8 ≤ (m^k)^d := by
    calc
      _ ≤ ⌈x⌉₊^19 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2 * ⌈x⌉₊^19 := by omega
      _ ≤ 2 * ⌈x⌉₊^19 * (k*m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hm)
      _ ≤ m^k := hedge
      _ ≤ (m^k)^d := Nat.le_self_pow hdim.ne' _
  obtain ⟨char, hinj, hmul, hval, L₀, E, hall, hact⟩ :=
    earlyN5AutoFamily109 e pick σ₀ ζ hζ hroot M D hDM ix Z proj x C ε hx hc hsize bad hb hleft
  refine ⟨char, hinj, hmul, hval, L₀, E, hall, ?_⟩
  intro q hq left right raw
  refine ⟨?_, fun _ _ => rfl⟩
  intro t z hz
  refine ⟨rfl, ?_⟩
  intro r u L E₁
  obtain ⟨heq, hrank, he⟩ := hall r u
  by_cases ha : r.2 = (pick t r.1).1
  · have hl := earlyN5ProjectedBudget106 e (pick t) z hz σ₀.toRingHom (fun _ => char)
      q hq (fun _ => hinj) divisionQ_mul (fun _ => hmul) M D hDM r ix (Z r u) proj
      (L₀ r u) (E r u) (by
        rw [frequencyIdeal_eq_auto σ₀ ζ hζ char hval M J r]
        exact heq) bad ε hrank he
    refine ⟨?_, ?_, ?_⟩
    · have h := hl.2.2.2.1
      simp only [jointFactors, if_pos ha, L, E₁, frequencyIdeal, globalShiftIdeal,
        activeFrequency_val e (pick t) z hz] at h ⊢
      exact h
    · simpa only [L, if_pos ha] using hl.1
    · simpa only [E₁, if_pos ha] using he
  · rw [inactiveIdeal e σ₀.toRingHom (fun _ => char) q hq (fun a => M a.1) (pick t) z
        (fun _ => hinj) divisionQ_mul (fun _ => hmul) r ha J]
    simp only [jointFactors, L, E₁, if_neg ha, add_zero]
    refine ⟨?_, by simp, ?_⟩
    · ext i j : 1
      simp [Matrix.one_apply]
    · intro i j
      simpa only [Matrix.zero_apply, norm_zero] using (norm_nonneg _).trans (he i j)
end Q484.CompareFull
