import U27FWSmallGridSameSampleStrong
import U27NoLargeImpliesNoEqual
import Q484.MovingCompare.Spaces

open Q484.Tensor Q484.Stopping Q484.Unnumbered20 Q484.MovingCompare Filter Asymptotics Real
open scoped Classical

theorem Q484.Tensor.u27NoEqualSameSampleCall : open Q484.Tensor Q484.Stopping Q484.Unnumbered20 Q484.MovingCompare Filter Asymptotics Real in open scoped Classical in
(∀ {κ : Type} [Fintype κ] [DecidableEq κ]
    {grid : ℕ → Finset ℤ} {passes : ℕ → ℤ → Prop} {m : ℕ → ℕ}
    (p : ∀ i : SmallGrid grid passes, SmallNode κ (m i.val.1) i.val.2
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i.val.1) / log 2)⌋₊ - 1))
    {D : ℕ → ℝ},
    (∀ᶠ t in atTop, 1 < D t) →
    (∀ᶠ i in smallLayers grid passes,
      D i.val.1 ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) →
    ((fun i => log ((p i).B : ℝ)) =o[smallLayers grid passes] (fun i => log (D i.val.1))) →
    ∀ (b : ℂ) (W : SmallGrid grid passes → Submodule ℚ ((Fin 3 × Fin 3) → ℚ))
      (U : ∀ i : SmallGrid grid passes, Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod (p i).N))
        (Multiplicative (p i).S × Fin (m i.val.1)) ℂ),
    (∀ i, (p i).T = (lattice (W i)).toAddSubgroup.map (reduceIntegral (p i).N)) →
    (∀ i, (p i).h = sepZ (2*Real.pi*Complex.I) b) →
    (∀ i : SmallGrid grid passes,
      let x := p i
      letI : NeZero x.N := x.hn
      letI : Fintype x.S := x.enumS
      U i * sampleJets (latticePair x.S)
        (latticeNode (fun j : Fin 3 × Fin 3 => x.h j.1 j.2)) (m i.val.1) = 1) →
    ∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z → ¬ U27Large.NoLarge κ b (m t) z) := by
  intro κ _ _ grid passes m p D hD hd hB b W U hT hh hU
  filter_upwards [u27FWSmallGridSameSampleStrong p hD hd hB 1 zero_lt_one] with t ht
  intro z hz hp hlarge
  let i : SmallGrid grid passes := ⟨(t,z),hz,hp⟩
  let x := p i
  letI : NeZero x.N := x.hn
  letI : Fintype x.S := x.enumS
  obtain ⟨hi,hidx,_,q,hq,_,hpow,_⟩ := ht z hz hp
  rw [hq] at hpow
  have h1 : 1 < (x.S.map x.g.toAddMonoidHom ⊔ x.T).index := by
    exact_mod_cast (hi.trans_le hidx)
  have h2 : x.B^(x.n+1) ≤ (x.S.map x.g.toAddMonoidHom ⊔ x.T).index := by
    change (x.B : ℝ)^(x.n+1) ≤ D t at hpow
    exact_mod_cast (hpow.trans hidx)
  have hu := hU i
  dsimp only at hu
  rw [hh i] at hu
  have hmem := x.hT
  have hmod : x.T = (lattice (W i)).toAddSubgroup.map (reduceIntegral x.N) := hT i
  rw [hmod] at hmem h1 h2
  have hne : U26.NoEqual κ b (m t) z := u27NoLargeImpliesNoEqual κ b (m t) z hlarge
  dsimp only [U26.NoEqual] at hne
  refine @hne x.N x.n x.B x.hn x.e x.he x.a x.lin x.S ((lattice (W i)).toAddSubgroup.map (reduceIntegral x.N)) x.enumS hmem (U i) hu x.g x.M x.hg h1 h2 x.hm x.basis x.s ?_
  intro j
  exact (x.dist j).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_self_pow (by decide : 4 ≠ 0) (m t))))
