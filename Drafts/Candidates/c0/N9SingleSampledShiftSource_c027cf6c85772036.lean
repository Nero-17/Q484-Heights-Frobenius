import Q484.SignedFull.SinglePaidFourSource27
open Q484.Height
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.NodeVary Q484.Stopping Matrix
theorem singleSampledShiftSourceN9 :
open Q484 Q484.CompareFull Q484.CompareFull.Split in
open Q484.Height in
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper in
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real in
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare in
open Q484.Crystal Q484.Mixed Q484.Local in
open scoped Classical in
open Q484.NodeVary Q484.Stopping Matrix in
∀ {F : Type} [Field F] {k d m : ℕ} [NeZero (m^k)] [NumberField F] {Vars : Type} [Nonempty (Fin ⌈(X m)^3⌉₊)]
    {E : ℝ} {D : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {τ : F →+* ℂ}
    {χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d₀ : ℕ}
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (rr : I → ZMod (m^k) × ZMod (m^k)) (cc : PairIndex I → ZMod (m^k))
    (ff : (I → ZMod (m^k) × ZMod (m^k)) → PairIndex I → ZMod (m^k))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^k)))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : (Fin k × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (MvPolynomial Vars F)) (y : Vars → F)
    (row col : (PairIndex I) → I) (z : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0)
    (ω : ℂ) (coeff : (Fin k → Col I (PairIndex I)) → ℂ)
    (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))
    (w : (Fin k → Fin d) → MvPolynomial Vars F) (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (b : ℝ),
    let D₁ := (singleShiftUnit23 ix single rr cc ff hf sh hs).choose
    let shift : Equiv.Perm (Multiplicative (Fin d → ZMod (m^k))) := ⟨fun y => Multiplicative.ofAdd (sh y.toAdd),
      fun y => Multiplicative.ofAdd (sh.symm y.toAdd), fun y => by simp, fun y => by simp⟩
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) shift
    let direction := globalFullTransform (fun _ : Fin k =>
      ω • ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix single single)ᵀ)
      (fun v => coeff (selectCol ∘ single ∘ v))
    Four (relabelGroup (g*D₁) S) (D:ℝ) b m
      ((ω^k) • (fun u : Fin k → Fin d =>
        tensorAction k (markedIncrementMatrix row col z n hn Ω A hA) coeff (selectCol ∘ single ∘ u))) →
    Four (relabelGroup (g*D₁) S) (D:ℝ) b m direction ∧
    LocalModel D E target power K Cside C (g*D₁) direction τ divisionQ (fun _ => χ)
      (fun i => MvPolynomial.eval y (w i)) ζ
      (fun r u => (waveShear perm (op r u)).map (MvPolynomial.eval y)) := by
  intro F instF k d m nz nf Vars nb E D target power K Cside C g τ χ h₀ ζ I ordI finI finPair finCol decCol d₀
  intro ix single rr cc ff hf sh hs hv op y row col z n hn Ω A hA ω coeff model w hw S b
  intro D₁ shift perm direction hfour
  constructor
  · unfold direction
    rw [globalFullTransform_omega]
    have keep := rank61SelectedIncrement row col z n hn Ω A hA 1
    simp only [one_smul] at keep
    rw [show globalFullTransform (fun _ : Fin k =>
          ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v)) =
        (fun u => tensorAction k (markedIncrementMatrix row col z n hn Ω A hA) coeff (selectCol ∘ single ∘ u))
        from funext (rank61SingleSelect single _ keep coeff)]
    exact hfour
  · have hD : ∀ y : Multiplicative (Fin d → ZMod (m^k)), (shift y).toAdd = D₁.val.mulVec y.toAdd :=
      fun y => (singleShiftUnit23 ix single rr cc ff hf sh hs).choose_spec y.toAdd
    have moved := model.fourierShift23 shift (singleRootDual25 D₁) (g*D₁)
      (fun _ => singleRootMatrix25 ζ χ hv D₁ shift hD)
      (fun κ => singleRootFrequency25 κ g D₁)
    rw [show (fun i => MvPolynomial.eval y (w i)) = h₀ from funext hw]
    exact moved

end Q484.CompareFull.Split
