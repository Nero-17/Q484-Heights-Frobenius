import Q484.MixedFull.JetRowCosts

open scoped Classical

theorem Q484.Mixed.u10NodeDiagonalCosts :
    ∀ {K F I S U E V : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [AddCommGroup I] [Fintype I] [DecidableEq I] [Nonempty I]
    {d J : ℕ} (q : ℕ) [Fact q.Prime] (place : Ideal (NumberField.RingOfIntegers K))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    (raw : U → Matrix (Q484.Smooth.JetIndex d J × I) (Q484.Smooth.JetIndex d J × I) (MvPolynomial V F))
    (a : S → I → (Fin d → ℕ) → E → F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ),
    (∀ (x : I) (P : F → Prop), P 0 →
      (∀ u (k t : Q484.Smooth.JetIndex d J) b, P ((raw u (k,x) (t,x)).coeff b)) →
      ∀ w j, (∑ t, j t) ≤ J → ∀ b, P (a w x j b)) →
    ∀ (sample : Finset I) (p B : ℕ) (bad : NumberField.FinitePlace F → Finset I)
      (bad' : NumberField.InfinitePlace F → Finset I) (H : ℝ) (b : NumberField.FinitePlace F → ℝ)
      (aa : NumberField.InfinitePlace F → ℝ) (A Hbudget recvHeight aMax : ℝ),
    sample.Nonempty → p^2 ≤ sample.card → R^31 ≤ (p:ℝ) →
    (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) →
    (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) →
    0 ≤ H → Q484.Local.ballThreshold F + sample.card * H ≤ B * Real.log 2 →
    (∀ x, Q484.Local.jointEnvelope (K := F)
      (fun z => ∃ u k t m, (raw u (k,x) (t,x)).coeff m = z) H) →
    (∀ (l : NumberField.FinitePlace F) u m x, x ∉ bad l → ∀ k t,
      l ((raw u (k,x) (t,x)).coeff m) ≤ (2:ℝ)^b l) →
    (∀ (l : NumberField.InfinitePlace F) u m x, x ∉ bad' l → ∀ k t,
      ‖l.embedding ((raw u (k,x) (t,x)).coeff m)‖ ≤ (2:ℝ)^aa l) →
    0 ≤ A → 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2:ℝ)^A →
    (∀ w, 0 ≤ b w) → (∀ w, 0 ≤ aa w) →
    (∀ s, Q484.Local.coefficientCost s b aa ≤ Hbudget) →
    (∀ v : ↥(IsDedekindDomain.primesOverFinset place (NumberField.RingOfIntegers F)),
      b (NumberField.FinitePlace.mk (Q484.Division.vPrime (NeZero.ne place) v)) ≤
        Q484.Local.receivingCost q recvHeight (NumberField.FinitePlace.mk (Q484.Division.vPrime (NeZero.ne place) v))) →
    (∀ v, aa v ≤ aMax) →
    (B + Hbudget + Real.log ((sample.card.factorial : ℝ)^c) / Real.log 2 + A) * Real.log 2 ≤ cost →
    max ((2:ℝ)^B) ((2:ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv →
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch →
    Q484.Mixed.jetRowCosts q place J a R c cost recv arch := by
  intro K F I S U E V _ _ _ _ _ _ _ _ _ d J q _ place _ _ raw a R c cost recv arch
  intro transfer sample p B bad bad' H b aa A Hbudget recvHeight aMax
  intro hs hp hp' hf ha hh hb hrow reg reg' hA hcst hb₀ haa hbudget hrate hmax hcost hrecv harch
  refine ⟨sample, p, B, bad, bad', H, b, aa, A, Hbudget, recvHeight, aMax,
    hs, hp, hp', hf, ha, hh, hb, ?_, ?_, ?_, hA, hcst, hb₀, haa, hbudget,
    hrate, hmax, hcost, hrecv, harch⟩
  · intro x
    obtain ⟨f, g, hfn, hgn, hfin, hinf, hfee⟩ := hrow x
    refine ⟨f, g, hfn, hgn, ?_, ?_, hfee⟩
    · rintro l _ ⟨w, j, hj, m, rfl⟩
      exact transfer x (fun z => l z ≤ Real.exp (f l))
        (by rw [map_zero]; exact (Real.exp_pos _).le)
        (fun u k t b => hfin l _ ⟨u, k, t, b, rfl⟩) w j hj m
    · rintro l _ ⟨w, j, hj, m, rfl⟩
      exact transfer x (fun z => ‖l.embedding z‖ ≤ Real.exp (g l))
        (by rw [map_zero, norm_zero]; exact (Real.exp_pos _).le)
        (fun u k t b => hinf l _ ⟨u, k, t, b, rfl⟩) w j hj m
  · intro l w x hx j hj m
    exact transfer x (fun z => l z ≤ (2 : ℝ) ^ b l)
      (by rw [map_zero]; positivity)
      (fun u k t b => reg l u b x hx k t) w j hj m
  · intro l w x hx j hj m
    exact transfer x (fun z => ‖l.embedding z‖ ≤ (2 : ℝ) ^ aa l)
      (by rw [map_zero, norm_zero]; positivity)
      (fun u k t b => reg' l u b x hx k t) w j hj m
