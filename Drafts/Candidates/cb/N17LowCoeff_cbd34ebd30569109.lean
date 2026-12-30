import Q484.CrystalFull.JetEmbedded
import Q484.Mixed.SeriesProduct
import Q484.HeightGrid.JetTail
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Order

namespace Q484.HeightGrid
open Q484.Mixed Q484.CrystalFull
open scoped Classical

theorem n17LowCoeff : ∀ {F K V σ α : Type} [Field F] [CharZero F] [Field K] [CharZero K] [DecidableEq α]
    (φ : F →+* K) (g : V → MvPowerSeries (Option σ) K)
    (S : Finset α) (P : α → ℕ → MvPolynomial V F) (A J : ℕ)
    (R : MvPowerSeries (Option σ) K),
    let Q := Q484.HeightGrid.jetCut (Q484.Mixed.seriesProduct S P) A
    (J : ENat) ≤ MvPowerSeries.order (R - Q484.CrystalFull.jetEval φ g Q) →
    ∀ m : Option σ →₀ ℕ, Finsupp.degree m < J →
      MvPowerSeries.coeff m R =
        ∑ h ∈ Finset.range (A + 1),
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset ↥S) h,
            MvPowerSeries.coeff m (∏ i : ↥S, Q484.CrystalFull.jetEval φ g (P i (k i))) := by
  intro F K V σ α _ _ _ _ _ φ g S P A J R Q horder m hm
  have hlt : ((Finsupp.degree m : ℕ) : ENat) < (J : ENat) := by exact_mod_cast hm
  refine (MvPowerSeries.coeff_eq_of_lt_order_sub (lt_of_lt_of_le hlt horder)).trans ?_
  dsimp only [Q, jetCut]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [seriesProduct_sum S P h, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_prod]

end Q484.HeightGrid
