import JMapTowerN22tors

namespace Q484.Crystal

open IsLocalRing

theorem n22PrimeToResidueUnit (R : Type*) [CommRing R] [IsLocalRing R]
    (p N : ℕ) [CharP (ResidueField R) p] (hp : ¬ p ∣ N) :
    IsUnit (N : R) := by
  apply (residue_ne_zero_iff_isUnit (N : R)).mp
  rw [map_natCast]
  exact mt (CharP.cast_eq_zero_iff (ResidueField R) p N).mp hp

theorem n22VectorKernelBijective (R : Type*) [CommRing R] [IsLocalRing R]
    (p N : ℕ) [CharP (ResidueField R) p] (hp : ¬ p ∣ N)
    (V : Type*) [AddCommGroup V] [Module R V] :
    Function.Bijective (fun v : V => N • v) := by
  have h : Function.Bijective (fun v : V => (N : R) • v) :=
    (n22PrimeToResidueUnit R p N hp).smul_bijective
  simpa only [Nat.cast_smul_eq_nsmul] using h

theorem n22PrimeToResidueCorrection (R : Type*) [CommRing R] [IsLocalRing R]
    (p N : ℕ) [CharP (ResidueField R) p] (hp : ¬ p ∣ N)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) [Module R f.ker] (a : H)
    (ha : N • a = 0) (lift : ∃ x, f x = a) :
    ∃! x, f x = a ∧ N • x = 0 :=
  n22UniqueCorrection f N (n22VectorKernelBijective R p N hp f.ker) a ha lift

end Q484.Crystal
