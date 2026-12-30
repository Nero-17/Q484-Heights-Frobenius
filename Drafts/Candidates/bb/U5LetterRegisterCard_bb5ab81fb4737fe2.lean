import U5RegisterBasisEquivalence
import Q484.FourierCut.GridShiftPhase

noncomputable section
namespace Q484.Sampling
open Q484.Compression Q484.Corners Q484.Smooth Q484.Readout Q484.Stopping
open Q484.Main Q484.FourierCut
open scoped Classical Fin.CommRing
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

theorem u5LetterTransport {n d k N : ℕ}
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (e : (Fin k → Fin d) ≃ Fin (d^k))
    (S₀ : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)) :
    let S := S₀.map (targetEquiv N (e.symm.trans (targetWord k h))).toAddMonoidHom
    S.index = S₀.index ∧
      S.map (targetEquiv N e).toAddMonoidHom =
        S₀.map (targetEquiv N (targetWord k h)).toAddMonoidHom := by
  intro S
  refine ⟨S₀.index_map_equiv (targetEquiv N (e.symm.trans (targetWord k h))), ?_⟩
  dsimp only [S]
  rw [AddSubgroup.map_map]
  apply congrArg (fun f => S₀.map f)
  apply AddMonoidHom.ext
  intro v
  funext i
  change v (targetWord k h (e.symm (e i))) = v (targetWord k h i)
  rw [e.symm_apply_apply]

theorem u5LetterRegisterCard {n k N m J J' L : ℕ} [NeZero N]
    (S₀ : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
    (hm : S₀.index = m) (hk : 2 ≤ k) (hJ : 1 ≤ J) (hJ' : 1 ≤ J') :
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let P₁ := ↥((fullSelectionIndices (Fin k) (Fin L × Fin d))ᶜ)
    let F := collapsedFull P₁ (Fin k → Fin L)
    let G := Multiplicative (FullGrid (Fin n) N)
    let Λ := S₀.map (targetEquiv N (targetWord k (flattenShift n))).toAddMonoidHom
    Nat.card (Subtype (allowedLabels (Fin L) (Λ : Set _)) ×
      ((RetainedBox F m J' × (Fin k × Fin L → G)) × (Fin k × Fin L → JetIndex d J))) =
      ((N^d * (J-1+d).choose d)^(k*L) * N^((1+d*L)^k-(d*L)^k) *
        (J'-1+((1+d*L)^k-(d*L)^k)).choose ((1+d*L)^k-(d*L)^k)) *
        N^(d^k * L^k) := by
  intro d P₁ F G Λ
  let e : (Fin k → Fin d) ≃ Fin (d^k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  let S := S₀.map (targetEquiv N (e.symm.trans (targetWord k (flattenShift n)))).toAddMonoidHom
  have ht := u5LetterTransport (flattenShift n) e S₀
  have hi : S.index = m := ht.1.trans hm
  have he : S.map (targetEquiv N e).toAddMonoidHom = Λ := ht.2
  have hc := u5RegisterBasisCard (L := L) (flattenShift n) e S hi hk hJ hJ'
  dsimp only at hc
  rw [he] at hc
  exact hc

end Q484.Sampling
