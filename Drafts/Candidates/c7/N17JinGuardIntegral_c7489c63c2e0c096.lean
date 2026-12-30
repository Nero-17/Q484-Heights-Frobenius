import Q484.HeightGrid.MarkProductIntegral
import Q484.HeightFull.HValueCommonLaw
import Q484.SignedDirection.UnifiedGuardHJetDen

namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Crystal MvPolynomial NumberField
open scoped NumberField Classical

theorem n17JinGuardIntegral {I J K : Type} [NormedField K] [NumberField K]
    (p base N factor A₁ jet : ℕ) (x y b g₂ s : K) (i : MarkIndex I J) (c : I → K)
    (S : MarkSeries I J K Unit)
    (hj : ∀ j, S.jet j () = C ((p:K)^3 * (initialX x y b g₂ j / (j.factorial:K))) * (C s)^j)
    (hi : ∀ j t, S.index j () t = .inl i)
    (hx : (base:K)*x ∈ (integralClosure ℤ K).toSubring)
    (hy : (base:K)^2*y ∈ (integralClosure ℤ K).toSubring)
    (hb : (base:K)*b ∈ (integralClosure ℤ K).toSubring)
    (hg : (base:K)^3*(g₂/2) ∈ (integralClosure ℤ K).toSubring)
    (hs : (N:K)*s ∈ (integralClosure ℤ K).toSubring) :
    S.layerIntegral c base N factor A₁ 1 jet := by
  obtain ⟨h,hx₀,hy₀,hb₀⟩ := initial_spec x y b g₂
  intro j _ t _
  cases t
  refine ⟨List.replicate j 1, 0, j+1, j, ?_, ?_, Nat.zero_le _, by omega, by omega, ?_⟩
  · intro a ha
    have : a = 1 := (List.mem_replicate.mp ha).2
    omega
  · simp
  have hX := (h.guardIntegral (integralClosure ℤ K).toSubring (base:K) (by simp)
    (by rwa [hx₀]) (by rwa [hy₀]) (by rwa [hb₀]) hg j).1
  let z : 𝓞 K := ⟨((base:K)^(j+1)*initialX x y b g₂ j)*((N:K)*s)^j*(p:K)^3,
    (integralClosure ℤ K).toSubring.mul_mem
      ((integralClosure ℤ K).toSubring.mul_mem hX ((integralClosure ℤ K).toSubring.pow_mem hs j))
      ((integralClosure ℤ K).toSubring.pow_mem (by simp) 3)⟩
  apply clearsGrid.dvd (d := base^(j+1) * j.factorial * N^j)
  · refine ⟨C z * X (.inl i)^j, ?_⟩
    have he : ((base^(j+1) * j.factorial * N^j : ℕ) : K) *
        (((p:K)^3 * (initialX x y b g₂ j / (j.factorial:K))) * s^j) =
        algebraMap (𝓞 K) K z := by
      change _ = ((base:K)^(j+1)*initialX x y b g₂ j)*((N:K)*s)^j*(p:K)^3
      have hn : (j.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      simp only [Nat.cast_mul, Nat.cast_pow]
      field_simp
      <;> ring
    simp only [MarkSeries.term, hj, hi, smallCoordinate, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, map_mul, map_pow, map_C, map_X]
    rw [← he]
    simp only [map_mul, map_pow, mul_assoc]
  · simp only [List.length_replicate, Nat.factorial_zero, mul_one]
    exact Nat.mul_dvd_mul_right _ (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _))

end Q484.HeightGrid
