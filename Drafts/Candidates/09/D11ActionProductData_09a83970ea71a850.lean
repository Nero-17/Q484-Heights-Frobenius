import Q484.HeightFull.ActionPolarRetract
import Q484.Rank.D11ProductLeft23

namespace Q484.Rank
open CategoryTheory
open scoped CategoryTheory.MonObj

theorem d11ActionProductData :
    ∀ (P : Q484.Geometry.AbelianVariety ℚ), Q484.HeightFull.ActionComplement ℚ → Q484.HeightFull.ActionIsogenyInverse ℚ → Q484.Rank.d11ProductData P := by
  intro P complement inverse
  apply d11ProductFromAddition23 P
  intro B i hi hcl
  obtain ⟨C, W, k, hk, q, hq, t, ht, ⟨lim⟩, ha, fin, sur⟩ := complement P B i hcl
  obtain ⟨u, hu, n, hn, inv⟩ := inverse W P ((q ≫ i) * (t ≫ k)) fin sur
  exact ⟨C, W, q, t, hq, ht, lim, k, hk, u, hu, n, hn, inv⟩

end Q484.Rank
