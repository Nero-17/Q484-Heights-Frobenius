import Q484.HeightFull.FiniteKummerBase

namespace Q484.Height
open WeierstrassCurve.Affine

theorem n18_kummer_over {K L I : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K] [IsAlgClosed L] [DecidableEq L] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (P : I → W.Point)
    (F : IntermediateField K L) [FiniteDimensional K F]
    {C ℓ : ℕ} (bound : finiteKummerBound W L P C)
    (prime : ℓ.Prime) (large : Module.finrank K F * C < ℓ)
    (Q : I → Point (W.baseChange L))
    (hQ : ∀ i, ℓ • Q i = weierstrassBasePoint W L (P i))
    (basis : killedBy ℓ (Point (W.baseChange L)) ≃+ (ZMod ℓ × ZMod ℓ))
    (u : I → ZMod ℓ × ZMod ℓ) :
    letI := weierstrassAction W L
    ∃ g : weierstrassKernel W L ℓ, g.val ∈ F.fixingSubgroup ∧
      ∀ i, g.val • Q i - Q i = (basis.symm (u i)).val ∧
        ∀ n x : ℤ, g.val • ((n*x) • Q i) - (n*x) • Q i =
          (n*x) • (basis.symm (u i)).val := by
  letI := weierstrassAction W L
  obtain ⟨H,hpos,hle,realize⟩ := finiteKummerBound_over W P F bound ℓ prime.pos Q hQ
  let t := fun i => basis.symm (u i)
  have ht : ℓ • t = 0 := by
    funext i
    apply Subtype.ext
    exact (t i).property
  have hc := prime.coprime_iff_not_dvd.mpr
    (show ¬ ℓ ∣ H.index from fun h => (not_le_of_gt (hle.trans_lt large)) (Nat.le_of_dvd hpos h))
  have hb : (ℓ : ℤ) * ℓ.gcdA H.index + (H.index : ℤ) * ℓ.gcdB H.index = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc.gcd_eq_one, Nat.cast_one]
  have he := congrArg (fun a : ℤ => a • t) hb
  simp only [add_smul, mul_comm (ℓ : ℤ) (ℓ.gcdA H.index),
    mul_comm (H.index : ℤ) (ℓ.gcdB H.index), mul_smul, natCast_zsmul,
    ht, smul_zero, zero_add, one_smul] at he
  have hm : t ∈ H := he ▸ H.zsmul_mem (H.nsmul_index_mem t) (ℓ.gcdB H.index)
  obtain ⟨g,hg,diff⟩ := realize t hm
  refine ⟨g,hg,fun i => ⟨diff i,?_⟩⟩
  intro n x
  have hd : g.val • Q i - Q i = (basis.symm (u i)).val := diff i
  rw [smul_comm g.val (n*x), ← smul_sub, hd]

end Q484.Height
