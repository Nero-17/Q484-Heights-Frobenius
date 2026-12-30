import EarlyN5PrincipalInput113
import Q484.CompareFull.PrincipalTransport
namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Compression Q484.Corners Q484.Mixed Q484.Upper Q484.PositiveSection
open scoped Classical NumberField
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem earlyN5PrincipalSplit116
    {k d m slots J : ℕ} [NeZero (m^k)] {β K Y I : Type}
    [Field K] [NumberField K] [Fintype β] [DecidableEq β] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (m^k)))
    (hroot : ζ ^ (m^k) = 1)
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (ix : JetIndex d J × (Multiplicative (Fin d → ZMod (m^k))) ≃ Y) (Z : Fin k × β → BoundedFrequency d m → Matrix Y Y K) (proj : Matrix Y Y K)
    (x C ε : ℝ) (hx : 8 ≤ x) (hc : 2^22*C ≤ x)
    (hk : 2 ≤ k) (hdim : 0 < d) (hm : 0 < m)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m) ≤ m^k) (bad : ℕ)
    (hb : ((bad + (1-proj).rank : ℕ) : ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))))
    {κ : Type} [Fintype κ] [DecidableEq κ] {count L : ℕ}
    (h : (Fin k → Fin d) → ℂ) (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod (m^k)))
    (coord : Fin count ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, σ₀.toRingHom (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (B H : ℝ) (hM : ∀ a i j, ‖M a i j‖ ≤ B) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hshift : (d:ℝ)*(B*m) ≤ Real.exp H)
    (hshiftExp : Real.exp ((J:ℝ)*H) ≤ (2:ℝ)^((m:ℝ)*x^45))
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * ((m^k) + ((m^k) : ℝ) * J)) ≤ Real.exp H)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod (m^k)) × (Fin k × β → JetIndex d J × (Multiplicative (Fin d → ZMod (m^k))))) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin (m^k)) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod (m^k)) × ((Fin k × β → JetIndex d J) ×
      (Fin (slots-k) → Fin (m^k)))) × P₁) ≃ Fin H₁)

    {c₀ : ℕ} {bound : ℝ} (hbnd : 0 ≤ bound)
    (hdv : ∀ i j, (c₀:K) * v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (hcount : 0 < count) (hn : Fintype.card (Fin k × β) ≤ ⌈x⌉₊^2) (hε : 0 ≤ ε)
    (hbig : 4*⌈x⌉₊^19*Fintype.card (Fin k × β)*d*(L + ((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card*(m-1)) ≤ J)
    (active : I → Fin count)
    (hleft : ∀ (r : Fin k × β) (u : BoundedFrequency d m), ∃ L₀ E : Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
      ((Z r u).submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r u + L₀ + E ∧
      L₀.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ char : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Kˣ, Function.Injective char ∧
    (∀ a c, char (a*c) = char a * char c) ∧
    (∀ a y, (char a y : K) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧
    ∃ L₀ E : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d J × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
    (∀ r u, ((Z r u).submatrix ix ix).map σ₀.toRingHom = autoFrequency (m^k) M J r u + L₀ r u + E r u ∧
      (L₀ r u).rank ≤ bad ∧ ∀ i j, ‖E r u i j‖ ≤ ε) ∧
    let q : Fin k × β → (Multiplicative (Fin d → ZMod (m^k))) → Fin d → ZMod (m^k) := divisionQ
    let hq : ∀ a, Function.Bijective (q a) := divisionQ_bijective
    let χ := fun _ : Fin k × β => char
    let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
    let P := allowedLabels β (↑(S.map (targetEquiv (m^k) e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod (m^k)))
    let pick := fun t => targetGridKey e coord (active t)
    let left := fun a w => (Z a w).submatrix ix ix * proj.submatrix ix ix
    let right := jetRight χ q full L J v ζ P m
    let raw := rawLetters (RetainedBox full m L) (Subtype P) idx pick left right
    let B₀ := (2:ℝ)^((m:ℝ)*x^45)
    let δ := (Fintype.card (Fin k × β):ℝ)*ε*(B₀+ε)^(Fintype.card (Fin k × β)-1)
    let W := (Fin k × β → JetIndex d J) × (Fin (slots-k) → Fin (m^k))
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m L) (Fin k × β) (Multiplicative (Fin d → ZMod (m^k))) d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv (m^k) e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod (m^k)))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod (m^k)) × W)) col
    let U := jointMatrix (fun a => simplexSampleU σ₀.toRingHom (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD σ₀.toRingHom (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let X := (Subtype (allowedLabels β (↑(S.map (targetEquiv (m^k) e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod (m^k))))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m L × (Fin k × β → (Multiplicative (Fin d → ZMod (m^k))))) × (Fin k × β → JetIndex d J))
    let ideal := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet (m^k) Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod (m^k)) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    ∃ r₂ : ℕ, (r₂:ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
      ∀ t l, boundedLetter m l → ∃ L' E' : Matrix X X ℂ,
        (raw (t,l)).map σ₀.toRingHom = ideal t l + L' + E' ∧ L'.rank ≤ r₂ ∧ ∀ i j, ‖E' i j‖ ≤ δ := by
  let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
  let P := allowedLabels β (↑(S.map (targetEquiv (m^k) e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod (m^k)))
  let pick := fun t => targetGridKey e coord (active t)
  obtain ⟨char,hinj,hmul,hval,L₀,E,hall₀,hs⟩ :=
    earlyN5PrincipalInput113 idx pick σ₀ ζ hζ hroot M D hDM ix Z proj x C ε hx hc hk hdim hm hedge bad hb full L v P B H hM hB hH hshift hshiftExp hleft
  refine ⟨char,hinj,hmul,hval,L₀,E,hall₀,?_⟩
  intro q hq χ full' P' pick' left right raw B₀ δ
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  exact principalSplit M h e S coord idx σ₀.toRingHom hdim m L J v hv ζ hζ q hq χ
    (fun _ => hinj) D hDM hB hM hD hH hr hJ orb row col hbnd hdv hall hroot hcount
    hx hc hb hn (by omega) hedge hB₀ hε (le_refl δ) divisionQ_mul (fun _ => hmul)
    hδ hbig active (fun t l => raw (t,l)) hs.1 hs.2
end Q484.CompareFull
