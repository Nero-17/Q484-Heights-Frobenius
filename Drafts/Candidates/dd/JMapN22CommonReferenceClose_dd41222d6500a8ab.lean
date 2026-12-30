import JMapN22NormalizedRationalJet
import JMapN22NormalizedBallEquiv
import Q484.CrystalFull.JetModelBall

open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem Q484.Crystal.n22CommonReferenceClose :
open Q484.Crystal Q484.CrystalFull IsLocalRing in
∀ (F : Type) [Field F] [NumberField F]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  (L : Type) [NormedField L] [IsUltrametricDist L]
  (g : v.adicCompletion F ≃+* L),
  (∀ x, ‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) →
  (∀ x, ‖g x‖ < 1 ↔ ‖x‖ < 1) →
  let O := ↥(v.adicCompletionIntegers F)
  let S := ↥(traceTransportBall L)
  let ι := algebraMap O (v.adicCompletion F)
  let φ := algebraMap F (v.adicCompletion F)
  let ψ := g.toRingHom.comp φ
  ∃ e : O ≃+* S, (∀ x : O, (e x : L) = g (ι x)) ∧
    let κ := ResidueField.mapEquiv e
    ∀ a : WeierstrassCurve.VariableChange (ResidueField O),
      ∃ (w : WeierstrassCurve.VariableChange O) (b : WeierstrassCurve.VariableChange F),
        w.map (residue O) = a ∧ w.map ι = b.map φ ∧
        ∀ (A B : WeierstrassCurve O) [A.IsElliptic] (E E₀ : WeierstrassCurve F),
          A.map ι = E.map φ → B.map ι = E₀.map φ →
          a • (B.map (residue O)) = A.map (residue O) →
          let A' := A.map e.toRingHom
          let B' := (w • B).map e.toRingHom
          let C := (A.map (residue O)).map κ.toRingHom
          A'.map (traceTransportBall L).subtype = E.map ψ ∧
          B'.map (traceTransportBall L).subtype = (b • E₀).map ψ ∧
          A'.map (residue S) = C ∧ B'.map (residue S) = C ∧
          ‖ψ (b • E₀).Δ‖ = 1 ∧
          (∀ j, ‖ψ (jetModelCoeffs (b • E₀) j)‖ ≤ 1) ∧
          (∀ j, ‖ψ (jetModelCoeffs E j) - ψ (jetModelCoeffs (b • E₀) j)‖ < 1) ∧
          ∀ (R : Type) [CommRing R] (β : R →+* S) (J₀ : WeierstrassCurve R),
            J₀.map ((residue S).comp β) = C →
            let f := (traceTransportBall L).subtype.comp β
            ∀ j : Fin 5,
              ‖ψ (jetModelCoeffs (b • E₀) j) - f (jetModelCoeffs J₀ j)‖ < 1 ∧
              ‖ψ (jetModelCoeffs E j) - f (jetModelCoeffs J₀ j)‖ < 1 := by
  intro F _ _ v L _ _ g hle hlt O S ι φ ψ
  obtain ⟨e, he⟩ := n22NormalizedBallEquiv F v L g hle
  refine ⟨e, he, ?_⟩
  intro κ a
  obtain ⟨w, b, hw, hb, hmodels⟩ := n22NormalizedRationalJet F v a
  refine ⟨w, b, hw, hb, ?_⟩
  intro A B _ E E₀ hA hB ha A' B' C
  obtain ⟨hred, _, hjet⟩ := hmodels A B E E₀ hA hB ha
  obtain ⟨hE, hE₀, _, hΔ, _, h₀, near⟩ := hjet L g.toRingHom hle hlt
  have hcomp : (traceTransportBall L).subtype.comp e.toRingHom = g.toRingHom.comp ι :=
    RingHom.ext he
  have hres : (residue S).comp e.toRingHom = κ.toRingHom.comp (residue O) := by
    ext x
    exact (ResidueField.map_residue (e : O →+* S) x).symm
  have left : A'.map (traceTransportBall L).subtype = E.map ψ := by
    dsimp only [A']
    rw [WeierstrassCurve.map_map, hcomp]
    exact hE
  have right : B'.map (traceTransportBall L).subtype = (b • E₀).map ψ := by
    dsimp only [B']
    rw [WeierstrassCurve.map_map, hcomp]
    exact hE₀
  have red (H : WeierstrassCurve O) :
      (H.map e.toRingHom).map (residue S) = (H.map (residue O)).map κ.toRingHom := by
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, hres]
  have redA : A'.map (residue S) = C := red A
  have redB : B'.map (residue S) = C := by
    dsimp only [B', C]
    rw [red, ← hred]
  refine ⟨left, right, redA, redB, hΔ, h₀, near, ?_⟩
  intro R _ β J₀ hJ f j
  have coeff {U V : Type} [CommRing U] [CommRing V] (H : WeierstrassCurve U)
      (α : U →+* V) : α (jetModelCoeffs H j) = jetModelCoeffs (H.map α) j := by
    fin_cases j <;> rfl
  have close (H : WeierstrassCurve S) (Z : WeierstrassCurve F)
      (hZ : H.map (traceTransportBall L).subtype = Z.map ψ) (hC : H.map (residue S) = C) :
      ‖ψ (jetModelCoeffs Z j) - f (jetModelCoeffs J₀ j)‖ < 1 := by
    rw [coeff Z ψ, ← hZ, ← coeff H (traceTransportBall L).subtype]
    apply (jetModelBall_residue_eq_iff (jetModelCoeffs H j) (β (jetModelCoeffs J₀ j))).mp
    change residue S (jetModelCoeffs H j) = ((residue S).comp β) (jetModelCoeffs J₀ j)
    rw [coeff, coeff, hC, hJ]
  exact ⟨close B' (b • E₀) right redB, close A' E left redA⟩
