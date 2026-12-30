import U29ActualTraceWitness
import Q484.ExtensionsFull.Extract

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression NumberField IsDedekindDomain Filter
open scoped NumberField Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

section
variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

/-- A single family of repeated blocks, indexed by the actual place,
sample and embedding. Its readout uses the original trace coefficients. -/
def U29TraceBlocks : Prop :=
  let T := ↥places × L × (F →ₐ[ℚ] ℂ)
  let State := Fin A × (I × H)
  let Endpt := EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))
  let coord := stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead
  ∃ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (change : T → ℕ → Fin 2 → Matrix State State ℂ)
    (right : T → Matrix State Endpt ℂ)
    (left : T → Matrix Endpt State ℂ),
    let read := fun z : T => fun j : SliceSlot n rows N ℓ =>
      (left z * gaugeProduct (fun i =>
        let letter := chainLetter (sliceWord n rows N ℓ j) i
        assignedBlocks (repeatedInput I (blocks z i letter)) + change z i letter) (rows*ℓ) *
        right z) (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j)
    (∀ z j b a i l, EntryRange digits B (blocks z j b a i l)) ∧
    (∀ z j b, (change z j b).rank ≤ ρ) ∧
    (∀ z j b i l, ‖change z j b i l‖ ≤ cap) ∧
    (∀ z i l, EntryRange digits B (right z i l)) ∧
    (∀ z i l, EntryRange digits B (left z i l)) ∧
    (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
      read z j = Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
    (∑ v ∈ places.attach, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v.val i),
      σ (lift v.val i) • sampleTensorFrob coord t (read (v,i,σ))) = traceVector Zpre
