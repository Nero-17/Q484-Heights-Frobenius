import Q484.Spectral.GaugeChain

namespace Q484.Spectral

theorem n4GaugeProductPrefix {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : ℕ → Matrix ι ι ℂ) (stations : ℕ)
    (h : ∀ k, k < stations → A k = B k) :
    gaugeProduct A stations = gaugeProduct B stations := by
  induction stations with
  | zero => rfl
  | succ n ih =>
    rw [gaugeProduct, gaugeProduct, h n (Nat.lt_succ_self n),
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

end Q484.Spectral
