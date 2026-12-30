import Q484.Spectral.GaussianLaurent

open Polynomial Q484.Spectral

theorem Q484.Spectral.n50GaussianPositiveShift :
∀ (L : ℕ) (P : Polynomial GaussianInt),
  let S := Q484.Spectral.gaussianSupport L P
  Q484.Spectral.gaussianSupport (L+1) (Polynomial.X * P) = S ∧
    Q484.Spectral.gaussianRealCoeff (L+1) (Polynomial.X * P) =
      (fun k : ℤ => if k ∈ S then Q484.Spectral.gaussianRealCoeff L P k else 0) := by
  intro L P S
  have hs : gaussianSupport (L+1) (X * P) = S := by
    ext k
    change k ∈ gaussianSupport (L+1) (X * P) ↔ k ∈ gaussianSupport L P
    unfold gaussianSupport
    constructor
    · intro hk
      obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hk
      cases n with
      | zero =>
        rw [mem_support_iff, coeff_X_mul_zero] at hn
        exact (hn rfl).elim
      | succ n =>
        rw [mem_support_iff, coeff_X_mul] at hn
        refine Finset.mem_image.mpr ⟨n, mem_support_iff.mpr hn, ?_⟩
        dsimp at he ⊢
        omega
    · intro hk
      obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hk
      refine Finset.mem_image.mpr ⟨n+1, ?_, ?_⟩
      · rw [mem_support_iff, coeff_X_mul]
        exact mem_support_iff.mp hn
      · dsimp at he ⊢
        omega
  refine ⟨hs, ?_⟩
  funext k
  by_cases hk : k ∈ S
  · rw [if_pos hk]
    obtain ⟨n, _, he⟩ := Finset.mem_image.mp (show k ∈ gaussianSupport L P from hk)
    change (n : ℤ) - L = k at he
    unfold gaussianRealCoeff
    rw [show (k + ((L+1 : ℕ) : ℤ)).toNat = n+1 by omega, coeff_X_mul,
      show (k + (L : ℤ)).toNat = n by omega]
  · rw [if_neg hk]
    unfold gaussianRealCoeff
    by_cases h : k + ((L+1 : ℕ) : ℤ) < 0
    · rw [show (k + ((L+1 : ℕ) : ℤ)).toNat = 0 by omega, coeff_X_mul_zero]
      rfl
    · have hz : (X * P).coeff (k + ((L+1 : ℕ) : ℤ)).toNat = 0 := by
        by_contra hne
        apply hk
        rw [← hs]
        unfold gaussianSupport
        refine Finset.mem_image.mpr ⟨_, mem_support_iff.mpr hne, ?_⟩
        dsimp
        omega
      rw [hz]
      rfl
