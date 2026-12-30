import Q484.SignedFull.SplitLocalized
import Q484.HeightFull.ChosenWaveSize
import Q484.TraceFull.AsymSample
import Q484.ExtensionsFull.Node
open Q484.TraceNext Q484.CompareFull Q484.Tensor Q484.Smooth Q484.Scales Q484.ExtensionsFull Q484.TraceFull Q484.MovingCompare Q484.Upper Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
theorem Q484.TraceNext.n10SplitSiteGeometry50 :
    ∀ {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d),
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    ∀ {E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F : Type} [Field F] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ},
      Q484.CompareFull.Split.LocalizedLetters (deg i : ℝ) E target power K Cside C S g direction τ I letters H b N s →
      0 < H ∧ 0 < b*s ∧ Fintype.card I ≤ 2^(u/2) ∧
      0 < Fintype.card (sliceData H b N s) ∧
      ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) ≤ (u:ℝ)/2 ∧
      Fintype.card (ReadIndex H b N s) ≤ 2^(3*u) := by
  intro seq deg paper k d hk hd
  filter_upwards [chosenWaveSize paper hk hd] with i dims
  intro m u E target power K Cside C S g direction Ξ F _ τ I _ _ letters H b N s hlocal
  refine hlocal (fun Y _ _ _ h n l t =>
    0 < h ∧ 0 < n*t ∧ Fintype.card Y ≤ 2^(u/2) ∧
    0 < Fintype.card (sliceData h n l t) ∧
    ((n*t:ℕ):ℝ) + logb 2 (Fintype.card (sliceData h n l t)) ≤ (u:ℝ)/2 ∧
    Fintype.card (ReadIndex h n l t) ≤ 2^(3*u)) ?_
  intro _ α _ _ _ _ _ _ β _ B _ _ _ hN hβ ss _ _ P₁ F₁ _ _ _ _ κ letters' Z hi
    shift reg M₀ D' hDM h hem hdir hM hD e L hL qG hqG
  intros
  obtain ⟨hH,_,hcard,hbits,_,hne,geometry⟩ := dims S qG hi hqG
  have hw := Fintype.card_pos_iff.mpr hne
  exact ⟨hH,hbits,hcard,hw,geometry,sampleEntryCard hw geometry⟩
