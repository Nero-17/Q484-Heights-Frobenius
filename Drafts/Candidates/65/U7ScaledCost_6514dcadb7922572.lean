import Q484.AddChange.Multiply
import U7JointBits

namespace Q484.Local

theorem u7ScaledCost : ∀ {F I W D : Type} [Field F] [NumberField F]
    (raw : W → I → Matrix D D F) (scalar : W → I → D → D → F)
    (power : W → I → D → D → ℕ) (J : ℕ)
    (hp : ∀ w i k l, power w i k l ≤ J)
    (H A : ℝ) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hr : ∀ i, Q484.Local.jointEnvelope (K := F)
      (fun z => ∃ w k l, raw w i k l = z) H)
    (hs : ∀ i, Q484.Local.jointEnvelope (K := F)
      (fun z => ∃ w k l, scalar w i k l = z) A)
    (keep : I → Prop) [DecidablePred keep],
    let M := fun w i => Matrix.of fun k l : D =>
      if keep i then raw w i k l * scalar w i k l ^ power w i k l else 0
    0 ≤ (H + J * A) / Real.log 2 ∧
    (∀ w i, ¬ keep i → M w i = 0) ∧
    (∀ i, Q484.Local.jointEnvelope (K := F)
      (fun z => ∃ w k l, raw w i k l = z ∨ M w i k l = z) (H + J * A)) ∧
    (∀ i, Q484.Local.groupRankHeight (F := F)
      (fun z => ∃ w k l, M w i k l = z) ((H + J * A) / Real.log 2)) := by
  intro F I W D _ _ raw scalar power J hp H A hh ha hr hs keep inst M
  have both (i : I) : jointEnvelope (K := F)
      (fun z => ∃ w k l, raw w i k l = z ∨ M w i k l = z) (H + J * A) := by
    have incl (z : F) (hz : ∃ w k l, raw w i k l = z ∨ M w i k l = z) :
        z = 0 ∨ ∃ (x y : F) (n : ℕ), (∃ w k l, raw w i k l = x) ∧
          (∃ w k l, scalar w i k l = y) ∧ n ≤ J ∧ x * y ^ n = z := by
      obtain ⟨w,k,l,he⟩ := hz
      rcases he with h | h
      · exact Or.inr ⟨_,_,0,⟨w,k,l,rfl⟩,⟨w,k,l,rfl⟩,Nat.zero_le _,by simpa using h⟩
      · by_cases hk : keep i
        · exact Or.inr ⟨_,_,power w i k l,⟨w,k,l,rfl⟩,⟨w,k,l,rfl⟩,hp w i k l,
            by simpa only [M, Matrix.of_apply, if_pos hk] using h⟩
        · exact Or.inl (by simpa only [M, Matrix.of_apply, if_neg hk] using h.symm)
    obtain ⟨f,b,hf,hb,hfin,hinf,hcost⟩ :=
      Q484.AddChange.jointEnvelope_multiply (hr i) (hs i) J
    exact ⟨f,b,hf,hb,fun v z hz => hfin v z (incl z hz),
      fun v z hz => hinf v z (incl z hz),hcost⟩
  refine ⟨div_nonneg (add_nonneg hh (mul_nonneg (Nat.cast_nonneg _) ha))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le, ?_, both, ?_⟩
  · intro w i hi
    ext k l
    simp [M, hi]
  · intro i
    apply u7JointBits
    obtain ⟨f,b,hf,hb,hfin,hinf,hcost⟩ := both i
    refine ⟨f,b,hf,hb,?_,?_,hcost⟩
    · rintro v z ⟨w,k,l,h⟩
      exact hfin v z ⟨w,k,l,Or.inr h⟩
    · rintro v z ⟨w,k,l,h⟩
      exact hinf v z ⟨w,k,l,Or.inr h⟩

end Q484.Local
