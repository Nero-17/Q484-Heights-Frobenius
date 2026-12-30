import Q484.MixedFull.CharacterTower
import Q484.SignedFull.RegActualEmbedding
import Q484.CompareFull.TransportLabels
import Q484.MixedFull.ArbitraryGrid

open Q484.Mixed Q484.Quant Q484.Readout Q484.Smooth Q484.Main Q484.Tensor Matrix
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

theorem Q484.Mixed.u10FixedMarkProlongations :
open Q484.Mixed Q484.Quant Q484.Readout Q484.Smooth Q484.Main Q484.Tensor Matrix in
open scoped Classical in
∀ {L K I E : Type} [Field L] [NumberField L] [Algebra L ℂ]
  [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
  [IsScalarTower ℚ L K] [IsGalois L K] [Fintype I] [DecidableEq I]
  [AddCommGroup E] [DistribMulAction (K ≃ₐ[L] K) E]
  {m k d : ℕ} [NeZero (m^k)] (σ₀ : K →ₐ[L] ℂ) (ζ : K)
  (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
  (index : Fin d ≃ Q484.Main.Letter I)
  (label : (I → ZMod (m^k)) →+ E) (hi : Function.Injective label)
  (ho : ∀ y, (m^k) • y = 0 → ∃ v, label v = y)
  (Q : E) (hf : ∀ γ : K ≃ₐ[L] K, γ • ((m^k) • Q) = (m^k) • Q),
  let mark := fun γ : K ≃ₐ[L] K => reindexUnit index (globalLetter label hi ho Q hf γ)
  let q := divisionQ (α := Fin k) (β := Fin ⌈(Q484.Scales.X m)^3⌉₊) (N := m^k) (d := d)
  ∃ χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Kˣ,
    Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
    (∀ a y, (χ a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
    ∀ ψ : K →ₐ[L] ℂ, ∃! γ : K ≃ₐ[L] K,
      orbitEmbedding (σ₀.restrictScalars ℚ) γ = ψ.restrictScalars ℚ ∧
      (∀ S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)), S.index = m →
        (relabelGroup (mark γ) S).index = m) ∧
      ∃ κ : (ZMod (m^k))ˣ, ψ ζ = ZMod.stdAddChar κ.val ∧
        ∀ r, let q' := globalFrequencies κ (↑(mark γ)⁻¹) q r
        Function.Bijective q' ∧
        (∀ a j, ∑ i, q' a i * (mark γ).val i j = κ.val * q r a j) ∧
        ∀ a (v : Q484.Main.Letter I → ZMod (m^k)),
          ψ (χ a (Multiplicative.ofAdd (v ∘ index)) : K) =
            ZMod.stdAddChar (dotProduct (q' a) (globalLetter label hi ho Q hf γ v ∘ index)) := by
  intro L K I E
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  intro m k d _ σ₀ ζ hζ hroot index label hi ho Q hf mark q
  obtain ⟨χ, hinj, hmul, hval⟩ := divisionCharacter d σ₀.toRingHom ζ hζ hroot
  refine ⟨χ, hinj, hmul, hval, ?_⟩
  intro ψ
  obtain ⟨γ, hγ⟩ := Q484.Signed.regActualEmbedding (Base := L)
    (σ₀.restrictScalars ℚ) (fun a => σ₀.commutes a) ψ
  refine ⟨γ, ⟨hγ, ?_, ?_⟩, ?_⟩
  · intro S hS
    exact Q484.CompareFull.transport_index (mark γ) S hS
  · obtain ⟨κ,hκ,hs⟩ := divisionFrequencies (α := Fin k)
      (β := Fin ⌈(Q484.Scales.X m)^3⌉₊) σ₀.toRingHom ζ hζ hroot χ hval ψ.toRingHom (mark γ)
    refine ⟨κ,hκ,?_⟩
    intro r q'
    obtain ⟨hb,hrow,hphase⟩ := hs r
    refine ⟨hb,hrow,?_⟩
    intro a v
    rw [← reindexUnit_mulVec]
    exact hphase a (Multiplicative.ofAdd (v ∘ index))
  · intro δ hδ
    exact Q484.Quant.orbitEmbedding_injective (F := L) (σ₀.restrictScalars ℚ)
      (hδ.1.trans hγ.symm)
