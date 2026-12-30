import JMapTowerN22path
import Q484.CrystalFull.TransportFiniteTangent

namespace Q484.Crystal

set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem n22PathInverse {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (a₀ a : Fin 5 → Q484.Crystal.traceTransportBall K)
    [(Q484.Crystal.n22Long a₀).IsElliptic] [(Q484.Crystal.n22Long a).IsElliptic]
    (π : Q484.Crystal.traceTransportBall K) (small : ‖(π : K)‖ < 1)
    (same : ∀ j, π ∣ a j - a₀ j) :
    let H := Q484.Crystal.n22Long a₀
    let H' := Q484.Crystal.n22Long a
    let i := (Q484.Crystal.traceTransportBall K).subtype
    H.map (IsLocalRing.residue _) = H'.map (IsLocalRing.residue _) ∧
    ∃ (d : Fin 5 → Q484.Crystal.traceTransportBall K) (T : Matrix (Fin 2) (Fin 2) K),
      (∀ j, a₀ j + π * d j = a j) ∧
      (∀ j, Q484.CrystalFull.jetModelCoeffs H' j = Q484.CrystalFull.jetModelCoeffs H j + π*d j) ∧
      Q484.CrystalFull.TransportLineIntrinsic H H' T ∧
      (∀ V, Q484.CrystalFull.TransportLineIntrinsic H H' V → V = T) ∧
      (T⁻¹).det = 1 ∧
      let J := Q484.CrystalFull.jetModelFive (i ∘ Q484.CrystalFull.jetModelCoeffs H) (i ∘ d)
      let A := J.c₄ * Polynomial.C (12 : K)⁻¹
      let B := J.c₆ * Polynomial.C (216 : K)⁻¹
      Q484.CrystalFull.TransportLineEndpoint A B (π : K) T ∧
      ∃ L : Matrix (Fin 2) (Fin 2) (PowerSeries K),
        L.map PowerSeries.constantCoeff = 1 ∧ L.det = 1 ∧
        (∃ h : (A^3-27*B^2).eval 0 ≠ 0,
          let r := Q484.CrystalFull.jetStandardBase (σ:=Unit) (RingHom.id K) A B h
          L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * L) ∧
        (∀ u : K, ‖u‖ < 1 → (∀ j k, L j k ∈ Q484.CrystalFull.jetConvergent u) ∧
          (∀ j k, L⁻¹ j k ∈ Q484.CrystalFull.jetConvergent u)) ∧
        ∃ (conv : ∀ j k, L j k ∈ Q484.CrystalFull.jetConvergent (π : K))
          (back : ∀ j k, L⁻¹ j k ∈ Q484.CrystalFull.jetConvergent (π : K)),
          Q484.CrystalFull.jetEndpointMatrix (π : K) L conv = T ∧
          Q484.CrystalFull.jetEndpointMatrix (π : K) L⁻¹ back = T⁻¹ ∧
          ∀ ξ : Fin 2 → K, Matrix.mulVec T (Matrix.mulVec T⁻¹ ξ) = ξ := by
  intro H H' i
  have coeff (v : Fin 5 → traceTransportBall K) :
      Q484.CrystalFull.jetModelCoeffs (n22Long v) = v := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨d,hd,_⟩ := n22IntegralPath a₀ a π same H.isUnit_Δ
  have diff : ∀ j, Q484.CrystalFull.jetModelCoeffs H' j =
      Q484.CrystalFull.jetModelCoeffs H j + π*d j := by
    intro j
    dsimp only [H,H']
    rw [coeff a,coeff a₀]
    exact (hd j).symm
  have zero := (Q484.CrystalFull.jetModelBall_residue_zero_iff π).mpr small
  have red (j : Fin 5) : IsLocalRing.residue (traceTransportBall K) (a₀ j) =
      IsLocalRing.residue (traceTransportBall K) (a j) := by
    rw [← hd j,map_add,map_mul,zero,zero_mul,add_zero]
  have eq : H.map (IsLocalRing.residue _) = H'.map (IsLocalRing.residue _) := by
    ext1
    · exact red 0
    · exact red 1
    · exact red 2
    · exact red 3
    · exact red 4
  obtain ⟨T,intrinsic,det,unique,_⟩ := Q484.CrystalFull.transportCrystalFinite p H H' eq
  have endpoint := intrinsic π d small diff
  refine ⟨eq,d,T,hd,diff,intrinsic,unique,det,?_⟩
  intro J A B
  change Q484.CrystalFull.TransportLineEndpoint A B (π : K) T at endpoint
  obtain ⟨hdisc,L,init,flow,ldet,_,all⟩ := Q484.CrystalFull.transportFiniteTangent p H d
  obtain ⟨conv,back,_,matchT,inv,act⟩ := all (π : K) small
  have value := (matchT T).mp endpoint
  refine ⟨endpoint,L,init,ldet,⟨hdisc,flow⟩,?_,conv,back,value,inv.trans (congrArg Inv.inv value),?_⟩
  · intro u hu
    obtain ⟨f,g,_⟩ := all u hu
    exact ⟨f,g⟩
  · intro ξ
    have h := act ξ
    rw [inv,value] at h
    exact h

end Q484.Crystal
