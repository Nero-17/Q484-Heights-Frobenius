import Q484.Criterion.DiscMasks
namespace Q484.Criterion
open Q484.Local Q484.Main Q484.Readout NumberField IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 3000000
theorem u8DiscSliceLiftRank : (open Q484.Local Q484.Main Q484.Readout Q484.Criterion NumberField IsDedekindDomain in
open scoped Classical in
∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {place : Ideal (𝓞 K)} [place.IsMaximal] {n N : ℕ} [NeZero N]
    {D U : Type} [Fintype D] [DecidableEq D]
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (bad : ↥(primesOverFinset place (𝓞 F)) → Fin N → Finset (Fin n → ZMod N))
    (c : ℕ)
    (h : ∀ w a, (bad w a).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N)),
    let G := FullGrid (Fin n) N
    let W := primesOverFinset place (𝓞 F)
    let accept := fun (w : ↥W) (y : G) =>
      let x := (discShear (b w)).symm y
      ∀ j, gridLabel x j ∉ bad w x.1
    ∀ (U₀ corr : Matrix (D × G) (D × G) F)
      (lift : Ideal (𝓞 F) → U → Matrix (D × G) (D × G) F),
    (∀ (w : ↥W) u, (lift w.val u).rank ≤
      (Finset.univ.filter (fun y => ¬ accept w (discPermutation b w.val y))).card * Fintype.card D +
        (1 - U₀).rank + (1 - corr).rank) →
    ∀ (w : ↥W) u, (lift w.val u).rank * N^2 ≤
      (n+1)*(2*c) * Fintype.card (D × G) +
        (1 - U₀).rank * N^2 + (1 - corr).rank * N^2) := by
  intro K F _ _ _ _ _ place _ n N _ D U _ _ b bad c h G W accept U₀ corr lift hl w u
  obtain ⟨rows, hrows, hkeep⟩ := grid_discard (bad w) (2*c) (h w)
  have sub : (Finset.univ.filter (fun y => ¬ accept w (discPermutation b w.val y))) ⊆ rows := by
    intro y hy
    by_contra hmem
    apply (Finset.mem_filter.mp hy).2
    rw [discPermutation_apply]
    change ∀ j, gridLabel ((discShear (b w)).symm (discShear (b w) y)) j ∉
      bad w ((discShear (b w)).symm (discShear (b w) y)).1
    rw [Equiv.symm_apply_apply]
    exact hkeep y hmem
  have bound := (Nat.mul_le_mul_right (N^2) (Finset.card_le_card sub)).trans hrows
  rw [Nat.card_eq_fintype_card] at bound
  refine (Nat.mul_le_mul_right (N^2) (hl w u)).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ le_rfl) le_rfl
  rw [Fintype.card_prod, Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right (Fintype.card D) bound).trans ?_
  change (n+1)*(2*c) * Fintype.card G * Fintype.card D ≤
    (n+1)*(2*c) * (Fintype.card D * Fintype.card G)
  exact le_of_eq (by ring)
end Q484.Criterion
