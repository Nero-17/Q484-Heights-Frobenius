import Q484.SignedFull.DirectJetPower
import Q484.CrystalFull.JetEmbedded
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Trunc

namespace Q484.HeightGrid
open Q484.Signed.Direct Q484.CrystalFull

theorem n17IndexCoeff : ∀ {F K A σ : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype A] [Finite σ]
    {n : ℕ} (e : Fin n ≃ Option σ)
    (index : (Fin n → ℕ) ≃ (Option σ →₀ ℕ))
    (hi : ∀ k i, index k (e i) = k i)
    (φ : F →+* K) (W : Fin n → A → MvPolynomial A K)
    (x : A → MvPowerSeries (Fin n) K)
    (hW : ∀ i j, MvPolynomial.aeval x (W i j) = MvPowerSeries.pderiv i (x j))
    (P : MvPolynomial A F) (k : Fin n → ℕ) (J : ℕ),
    let g := fun j => MvPowerSeries.rename e.toEmbedding (x j)
    MvPolynomial.coeff (index k) (MvPowerSeries.truncTotal J (Q484.CrystalFull.jetEval φ g P)) =
      if (∑ i, k i) < J then
        MvPolynomial.aeval (fun j => MvPowerSeries.constantCoeff (x j))
          (Q484.Mixed.mixedJetPoly W (fun _ : Unit => MvPolynomial.map φ P) () k)
      else 0 := by
  classical
  intro F K A σ _ _ _ _ _ _ n e index hi φ W x hW P k J g
  have hm : index k = Finsupp.embDomain e.toEmbedding (Finsupp.equivFunOnFinite.symm k) := by
    apply Finsupp.ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hi]
    exact (Finsupp.embDomain_apply_self e.toEmbedding (Finsupp.equivFunOnFinite.symm k) i).symm
  have hd : Finsupp.degree (index k) = ∑ i, k i := by
    letI := Fintype.ofFinite (Option σ)
    rw [Finsupp.degree_eq_sum, ← Equiv.sum_comp e (fun j => index k j)]
    simp only [hi]
  have he (Q : MvPolynomial A K) : MvPolynomial.aeval g Q =
      MvPowerSeries.rename e.toEmbedding (MvPolynomial.aeval x Q) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rfl
  rw [MvPowerSeries.coeff_truncTotal_eq_ite, hd, jetEval_map, he, hm,
    MvPowerSeries.coeff_embDomain_rename,
    mixedJetPoly_power W (fun _ : Unit => MvPolynomial.map φ P) x hW () k]

end Q484.HeightGrid
