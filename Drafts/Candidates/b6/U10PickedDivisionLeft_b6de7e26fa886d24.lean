import Q484.ChartPhysical.DivisionLeft
import Q484.MixedFull.ProjectedLeft

open scoped Classical
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
theorem Q484.ChartPhysical.u10PickedDivisionLeft :
    ∀ {n N J k m : ℕ} [NeZero N] {β Λ F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (τ : F →+* ℂ) (ζ : F) (_ : τ ζ = ZMod.stdAddChar (1 : ZMod N)),
    let d := Fintype.card (Fin 1 × Q484.Main.Letter (Fin n))
    let G := Multiplicative (Fin d → ZMod N)
    let Y := Q484.Smooth.JetIndex d J × Q484.Readout.FullGrid (Fin n) N
    let X := Q484.Smooth.JetIndex d J × G
    let e := Q484.ChartPhysical.divisionJetEquiv n N J
    ∀ (raw : Λ → Matrix Y Y F) (proj : Matrix Y Y F)
      (freq : Λ → Fin d → ℤ)
      (pick : Fin k × β → Q484.CompareFull.BoundedFrequency d m → Λ)
      (bad : ℕ) (ε : ℝ),
    (∀ r w, freq (pick r w) = -w.val) →
    (∀ a, ∃ D E : Matrix Y Y ℂ, (raw a).map τ =
      Q484.Arch.shiftedJet (Q484.Smooth.jetIndices d J)
        (Q484.Smooth.globalJetOrder (Q484.Readout.FullGrid (Fin n) N) d J) 1
        (Q484.Readout.physicalJet (N := N) (Q484.FourierCut.flattenShift n) period t mark (freq a)) + D + E ∧
      D.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    let left := fun r w => (raw (pick r w) * proj).submatrix e e
    ∀ χ : G → G →* Fˣ, (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ r w, ∃ L B : Matrix X X ℂ,
        (left r w).map τ =
          Q484.CompareFull.frequencyIdeal τ (fun _ => χ) Q484.Mixed.divisionQ Q484.Mixed.divisionQ_bijective
            (fun _ => Q484.Readout.shiftBasisMatrix (Q484.FourierCut.flattenShift n) period t mark) J r w + L + B ∧
        L.rank ≤ bad + (1-proj).rank ∧ ∀ i j, ‖B i j‖ ≤ ε := by
  intro n N J k m _ β Λ F V _ _ _ period t mark τ ζ hζ d G Y X e raw proj freq pick bad ε hpick hraw left χ hχ
  let ideal := fun (r : Fin k × β) (w : Q484.CompareFull.BoundedFrequency d m) =>
    Q484.CompareFull.frequencyIdeal τ (fun _ => χ) Q484.Mixed.divisionQ Q484.Mixed.divisionQ_bijective
      (fun _ => Q484.Readout.shiftBasisMatrix (Q484.FourierCut.flattenShift n) period t mark) J r w
  have h : ∀ (r : Fin k × β) (w : Q484.CompareFull.BoundedFrequency d m),
      ∃ L B : Matrix X X ℂ, ((raw (pick r w)).submatrix e e).map τ = ideal r w + L + B ∧
        L.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ ε := by
    intro r w
    obtain ⟨D, E, he, hd, hb⟩ := hraw (pick r w)
    rw [hpick r w] at he
    refine ⟨D.submatrix e e, E.submatrix e e, ?_, by rw [Matrix.rank_submatrix]; exact hd,
      fun i j => hb (e i) (e j)⟩
    unfold ideal
    rw [← Q484.ChartPhysical.divisionLeftIdeal period t mark τ ζ hζ χ hχ r w J]
    exact congrArg (fun A : Matrix Y Y ℂ => A.submatrix e e) he
  exact (Q484.Mixed.projectedLeft e
    (fun z : (Fin k × β) × Q484.CompareFull.BoundedFrequency d m => raw (pick z.1 z.2))
    proj τ ideal bad ε h).2
