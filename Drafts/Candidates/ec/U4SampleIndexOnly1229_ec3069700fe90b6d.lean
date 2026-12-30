import Q484.Main.SelectedSequence
open Q484.Main Q484.Readout Q484.Scales Q484.Stopping
namespace Q484.ShiftU4
open scoped Classical

theorem u4SampleIndexOnly1229 {n k p b d r j q : ℕ} {τ : ℂ}
    {U : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    (h : SelectedAt k τ U v p b d r j q) :
    let F := stageSystem k τ U v d (level b d) (cutoff b) r j
    let P := primeWindowSet (window b r j)
    let m := sampledIndex F P q
    let N := m ^ k
    0 < N ∧ ∃ (hq : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
      ∀ C : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Letter (Fin n)) → ZMod l.val),
        (∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (C l)) →
        let S₀ := samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter (Fin n))) P hq hd C
        S₀.index = m := by
  intro F P m N
  obtain ⟨_,_,_,_,_,hN,hq,hd,hop⟩ := h.sampling
  exact ⟨hN,hq,hd,fun C hC => (hop C hC).1⟩

#print axioms u4SampleIndexOnly1229
end Q484.ShiftU4
