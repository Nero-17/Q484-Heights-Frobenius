import EarlyN5DivisionFactors115
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners Q484.Mixed
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem earlyN5DivisionProjection117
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
    (B H : ℝ) (hM : ∀ a i j, ‖M a i j‖ ≤ B) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hshift : (d:ℝ)*(B*m) ≤ Real.exp H)
    (hshiftExp : Real.exp ((J:ℝ)*H) ≤ (2:ℝ)^((m:ℝ)*x^45))
    (hleft : ∀ (r : Fin k × β) (u : BoundedFrequency d m), ∃ L₀ E : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
      ((Z r u).submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r u + L₀ + E ∧
      L₀.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ char : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Kˣ, Function.Injective char ∧
    (∀ a c, char (a*c) = char a * char c) ∧
    (∀ a y, (char a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
    ∀ χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Kˣ,
    (∀ a y, (χ a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) →
    χ = char ∧
    ∃ L₀ E : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
    (∀ r u, ((Z r u).submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r u + L₀ r u + E r u ∧
      (L₀ r u).rank ≤ bad ∧ ∀ i j, ‖E r u i j‖ ≤ ε) ∧
    let q : Fin k × β → (Multiplicative (Fin d → ZMod (m^k))) → Fin d → ZMod (m^k) := divisionQ
    let hq : ∀ a, Function.Bijective (q a) := divisionQ_bijective
    let left := fun a w => (Z a w).submatrix ix ix * proj.submatrix ix ix
    let right := jetRight (fun _ => χ) q full height J v ζ P m
    let raw := rawLetters (RetainedBox full m height) (Subtype P) e pick left right
    (∀ r w, let L := L₀ r w - (((Z r w) * (1-proj)).submatrix ix ix).map σ₀.toRingHom
      left r w = ((Z r w) * proj).submatrix ix ix ∧
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom (fun _ => χ) q hq (fun a => M a.1) J r w + L + E r w ∧
      L.rank ≤ bad + (1-proj).rank ∧ ∀ i j, ‖E r w i j‖ ≤ ε) ∧
    (∀ (t : I) (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      (∀ a i j, ‖globalShiftIdeal σ₀.toRingHom J (fun _ => χ) q hq (fun a => M a.1) e
        (activeShift (activeEmbedding e (pick t)) z) a i j‖ ≤ (2:ℝ)^((m:ℝ)*x^45)) ∧
      raw (t,.inl z) = globalBlocks (fun _ : Subtype P =>
        globalShiftJointField (RetainedBox full m height) (jointFactors e (pick t) left z)) ∧
      ∀ r : Fin k × β,
        let u := activeFrequency (m := m) e (pick t) z r
        let L := if r.2 = (pick t r.1).1 then
          L₀ r u - (((Z r u) * (1-proj)).submatrix ix ix).map σ₀.toRingHom else 0
        let E₁ := if r.2 = (pick t r.1).1 then E r u else 0
        (jointFactors e (pick t) left z r).map σ₀.toRingHom =
          globalShiftIdeal σ₀.toRingHom J (fun _ => χ) q hq (fun a => M a.1) e
            (activeShift (activeEmbedding e (pick t)) z) r + L + E₁ ∧
        L.rank ≤ bad + (1-proj).rank ∧ ∀ i j, ‖E₁ i j‖ ≤ ε) ∧
    ∀ t (s : Finset (Fin k)), let a := -((-1:ℤ)^(k-s.card))
      raw (t,.inr s) = globalBlocks (fun y : Subtype P =>
        globalJet full m height J (fun i j => (a:K) * v i j) (fun _ => χ) (ζ ^ a) q y.val) := by
  obtain ⟨char, hinj, hmul, hval, same⟩ :=
    earlyN5DivisionFactors115 e pick σ₀ ζ hζ hroot M D hDM ix Z proj x C ε hx hc hk hdim hm hedge bad hb full height v P B H hM hB hH hshift hshiftExp hleft
  refine ⟨char, hinj, hmul, hval, ?_⟩
  intro χ hχ
  obtain ⟨eq, L₀, E, hall, hs⟩ := same χ hχ
  refine ⟨eq, L₀, E, hall, ?_⟩
  intro q hq left right raw
  refine ⟨?_, hs⟩
  intro r w L
  obtain ⟨he, hrank, heps⟩ := hall r w
  refine ⟨?_, ?_, ?_, heps⟩
  · unfold left
    rw [Matrix.submatrix_mul_equiv]
  · have hp : (left r w).map σ₀.toRingHom = ((Z r w).submatrix ix ix).map σ₀.toRingHom -
        (((Z r w) * (1-proj)).submatrix ix ix).map σ₀.toRingHom := by
      unfold left
      rw [Matrix.submatrix_mul_equiv, Matrix.mul_sub, Matrix.mul_one]
      ext i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply, map_sub]
      abel
    unfold L
    have hf : frequencyIdeal σ₀.toRingHom (fun _ => χ) q hq (fun a => M a.1) J r w = autoFrequency (m^k) M J r w :=
      frequencyIdeal_eq_auto σ₀ ζ hζ χ hχ M J r w
    rw [hp, he, hf]
    abel
  · unfold L
    rw [sub_eq_add_neg]
    refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add hrank ?_)
    have hmapped := Q484.General.mapped_difference_rank σ₀.toRingHom
      (0 : Matrix (JetIndex d J × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d J × Multiplicative (Fin d → ZMod (m^k))) K)
      (((Z r w) * (1-proj)).submatrix ix ix)
    have hz : (0 : Matrix (JetIndex d J × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d J × Multiplicative (Fin d → ZMod (m^k))) K).map σ₀.toRingHom = 0 := by
      ext i j
      simp
    have hneg : -((Z r w * (1-proj)).submatrix ix ix) = ((-(Z r w)) * (1-proj)).submatrix ix ix := by
      rw [neg_mul]
      rfl
    rw [hz, zero_sub, zero_sub, hneg] at hmapped
    exact hmapped.trans ((Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_mul_le_right _ _))
end Q484.CompareFull
