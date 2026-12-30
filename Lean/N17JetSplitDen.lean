import Q484.HeightGrid.MarkSum
import Q484.Smooth.MultiJet

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Smooth MvPolynomial NumberField
open scoped Classical

theorem n17JetSplitDen {I J F T U : Type} [Field F] [NumberField F]
    {l J₁ : ℕ} (k : JetIndex l J₁)
    (P : (Fin l → ℕ) → MarkSeries I J F T)
    (Q : (Fin l → ℕ) → MarkSeries I J F U)
    (c : I → F) (base N factor A₁ d e : ℕ)
    (hp : ∀ b, jetDegree b < J₁ →
      (P b).layerIntegral c base N factor A₁ d (jetDegree b))
    (hq : ∀ b, jetDegree b < J₁ →
      (Q b).layerIntegral c base N factor A₁ e (jetDegree b)) :
    let W := MarkSeries.sum (Finset.Iic k.val)
      (fun i => (P (k.val - i)).multiply (Q i))
    (∀ i ∈ Finset.Iic k.val, jetDegree (k.val - i) + jetDegree i = jetDegree k.val) ∧
      W.layerIntegral c base N factor A₁ (d+e) J₁ ∧
      clearsGrid (jetDenominator base N factor A₁ (d+e) J₁) (jetCut (W.layer c) A₁) := by
  intro W
  have splitDegree (i : Fin l → ℕ) (hi : i ∈ Finset.Iic k.val) :
      jetDegree (k.val - i) + jetDegree i = jetDegree k.val := by
    unfold jetDegree
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel ((Finset.mem_Iic.mp hi) j))
  have hw : W.layerIntegral c base N factor A₁ (d+e) J₁ := by
    refine MarkSeries.layerIntegral.sum (Finset.Iic k.val)
      (fun i => (P (k.val - i)).multiply (Q i)) ?_
    intro i hi h hh b hb
    have hsum : jetDegree (k.val - i) + jetDegree i < J₁ :=
      (splitDegree i hi).trans_lt k.property
    have hleft := hp (k.val - i) (by omega)
    have hright := hq i (by omega)
    obtain ⟨orders,r,u,v,ho,hs,hr,hu,hv,hc⟩ :=
      MarkSeries.layerIntegral.multiply hleft hright h hh b hb
    exact ⟨orders,r,u,v,ho,hs,by omega,by omega,by omega,hc⟩
  exact ⟨splitDegree, hw, hw.toIntegral.clear⟩

end Q484.HeightGrid
