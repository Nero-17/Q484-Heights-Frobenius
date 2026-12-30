import Q484.Division.IntegralNorm
import Q484.HeightFull.HValueJetLong
import Q484.HeightFull.SpreadPoint

namespace Q484.Native1421

theorem hp17FiniteBad {F : Type} [Field F] [NumberField F]
    (M : WeierstrassCurve F) (N : ℕ) (pos : 0 < N) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ p ∣ N ∧
        ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
          (g : F →+* L), ‖g M.a₁‖ ≤ 1 ∧ ‖g M.a₂‖ ≤ 1 ∧ ‖g M.a₃‖ ≤ 1 ∧
            ‖g M.a₄‖ ≤ 1 ∧ ‖g M.a₆‖ ≤ 1 := by
  classical
  have den (x : F) : ∃ m : ℕ, m ≠ 0 ∧ IsIntegral ℤ ((m : F) * x) := by
    obtain ⟨m, hm, c, hc, _⟩ :=
      NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
    refine ⟨m, hm, ?_⟩
    rw [hc]
    exact c.property
  choose d hd hi using den
  let coeffs : Finset F := {M.a₁, M.a₂, M.a₃, M.a₄, M.a₆}
  refine ⟨N.primeFactors ∪ coeffs.biUnion (fun x => (d x).primeFactors), ?_, ?_⟩
  · intro p h
    rcases Finset.mem_union.mp h with hN | hM
    · exact (Nat.mem_primeFactors.mp hN).1
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hM
    exact (Nat.mem_primeFactors.mp hx).1
  intro p hp good
  refine ⟨fun h => good (Finset.mem_union.mpr (.inl
    (Nat.mem_primeFactors.mpr ⟨hp.out, h, Nat.ne_of_gt pos⟩))), ?_⟩
  intro L instField instUltra instAlg g
  have bound (x : F) (hx : x ∈ coeffs) : ‖g x‖ ≤ 1 := by
    have cop : ¬ p ∣ d x := fun h => good (Finset.mem_union.mpr (.inr
      (Finset.mem_biUnion.mpr ⟨x, hx, Nat.mem_primeFactors.mpr ⟨hp.out, h, hd x⟩⟩)))
    have unit : ‖(d x : L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) (d x), norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
    have h := Q484.Quant.integral_norm_le_one (IsIntegral.map g.toIntAlgHom (hi x))
    change ‖g ((d x : F) * x)‖ ≤ 1 at h
    rwa [map_mul, map_natCast, norm_mul, unit, one_mul] at h
  exact ⟨bound _ (by simp [coeffs]), bound _ (by simp [coeffs]),
    bound _ (by simp [coeffs]), bound _ (by simp [coeffs]), bound _ (by simp [coeffs])⟩

end Q484.Native1421
