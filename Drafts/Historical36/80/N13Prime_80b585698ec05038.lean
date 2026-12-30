import StoppedCommonLayer

namespace Q484.Stopping

theorem n13PrimeIndex {G : Type} [AddCommGroup G]
    (primes : Finset ℕ) (hprime : ∀ l ∈ primes, Nat.Prime l)
    (S : AddSubgroup G)
    (hlocal : ∀ l ∈ primes, l ∣ S.index) :
    (∏ l ∈ primes, l) ∣ S.index := by
  classical
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpp := hprime p (Finset.mem_insert_self _ _)
    have hcop : p.Coprime (∏ l ∈ s, l) := by
      apply hpp.coprime_iff_not_dvd.mpr
      intro h
      obtain ⟨l, hl, hd⟩ := hpp.dvd_finset_prod_iff.mp h
      have he := (Nat.prime_dvd_prime_iff_eq hpp
        (hprime l (Finset.mem_insert_of_mem hl))).mp hd
      exact hp (he.symm ▸ hl)
    exact hcop.mul_dvd_of_dvd_of_dvd (hlocal p (Finset.mem_insert_self _ _))
      (ih (fun l hl => hprime l (Finset.mem_insert_of_mem hl))
        (fun l hl => hlocal l (Finset.mem_insert_of_mem hl)))

theorem n13PrimeIndexBound {G : Type} [AddCommGroup G]
    (primes : Finset ℕ) (hprime : ∀ l ∈ primes, Nat.Prime l)
    (S : AddSubgroup G) (hpos : 0 < S.index)
    (hlocal : ∀ l ∈ primes, l ∣ S.index) :
    (∏ l ∈ primes, l) ≤ S.index :=
  Nat.le_of_dvd hpos (n13PrimeIndex primes hprime S hlocal)

end Q484.Stopping
