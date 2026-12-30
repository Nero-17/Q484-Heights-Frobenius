import Q484.HeightGrid.MarkSum

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal MvPolynomial NumberField
open scoped Classical

theorem n17WholeWordDen {I J F A : Type} [Field F] [NumberField F]
    {T U : A → Type} (s : Finset A)
    (P : ∀ a, MarkSeries I J F (T a)) (Q : ∀ a, MarkSeries I J F (U a))
    (c : I → F) (base N factor A₁ D J₁ : ℕ) (d e p q : A → ℕ)
    (hp : ∀ a ∈ s, (P a).layerIntegral c base N factor A₁ (d a) (p a))
    (hq : ∀ a ∈ s, (Q a).layerIntegral c base N factor A₁ (e a) (q a))
    (hd : ∀ a ∈ s, d a + e a ≤ D) (hj : ∀ a ∈ s, p a + q a ≤ J₁) :
    let W := MarkSeries.sum s (fun a => (P a).multiply (Q a))
    W.layerIntegral c base N factor A₁ D J₁ ∧
      clearsGrid (jetDenominator base N factor A₁ D J₁) (jetCut (W.layer c) A₁) := by
  intro W
  have hw : W.layerIntegral c base N factor A₁ D J₁ := by
    refine MarkSeries.layerIntegral.sum s (fun a => (P a).multiply (Q a)) ?_
    intro a ha h hh b hb
    have hdeg := hd a ha
    have hjet := hj a ha
    obtain ⟨l,k,u,v,hl,hs,hk,hu,hv,hc⟩ :=
      MarkSeries.layerIntegral.multiply (hp a ha) (hq a ha) h hh b hb
    exact ⟨l,k,u,v,hl,hs,by omega,by omega,by omega,hc⟩
  exact ⟨hw, hw.toIntegral.clear⟩

end Q484.HeightGrid
