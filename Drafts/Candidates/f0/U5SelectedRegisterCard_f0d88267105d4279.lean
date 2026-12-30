import U4SampleIndexOnly1229
import U5LetterRegisterCard
open Q484.Main Q484.Readout Q484.Scales Q484.Stopping Q484.FourierCut
open Q484.Compression Q484.Corners Q484.Smooth
open scoped Classical Fin.CommRing
namespace Q484.Sampling
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

theorem u5SelectedRegisterCard {n k p b d r j q : ℕ} {τ : ℂ}
    {U : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    (hk : 2 ≤ k) (h : SelectedAt k τ U v p b d r j q) :
    let F := stageSystem k τ U v d (level b d) (cutoff b) r j
    let P := primeWindowSet (window b r j)
    let m := sampledIndex F P q
    let N := m ^ k
    0 < N ∧ ∃ (hq : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
      ∀ C : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Letter (Fin n)) → ZMod l.val),
        (∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (C l)) →
        let S₀ := samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter (Fin n))) P hq hd C
        S₀.index = m ∧
        ∀ (L J J' : ℕ), 1 ≤ J → 1 ≤ J' →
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
  intro F P m N
  obtain ⟨hN,hq,hd,hi⟩ := Q484.ShiftU4.u4SampleIndexOnly1229 h
  refine ⟨hN,hq,hd,?_⟩
  intro C hC S₀
  have hm : S₀.index = m := hi C hC
  refine ⟨hm,?_⟩
  intro L J J' hJ hJ'
  letI : NeZero N := ⟨hN.ne'⟩
  exact u5LetterRegisterCard (L := L) S₀ hm hk hJ hJ'

end Q484.Sampling
