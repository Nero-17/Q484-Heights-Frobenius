import U29ActualTraceBlocks
import Q484.MovingCompare.RoundNetwork
import Q484.Criterion.EntryFactors

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem u29_read_slot {κ : Type} [Fintype κ] [DecidableEq κ]
    (n rows N ℓ : ℕ) (M : (Fin (rows*ℓ) → Fin 2) → ℕ → Matrix κ κ ℂ)
    (left : Matrix (EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) κ ℂ)
    (right : Matrix κ (EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) ℂ)
    (j : Entry (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) :
    let read := fun a : SliceSlot n rows N ℓ =>
      (left * gaugeProduct (M (sliceWord n rows N ℓ a)) (rows*ℓ) * right)
        (sliceOutput n rows N ℓ a) (sliceInput n rows N ℓ a)
    roundChain M left right j =
      stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead j.1 j.2 read := by
  intro read
  let z := sliceCoords n rows N ℓ j
  change roundChain M left right j = read ((z.1,z.2.1),z.2.2)
  simp only [roundChain, read, sliceWord, sliceInput, sliceOutput, z, sliceCoords,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

def u29TraceWeight (z : ↥places × L × (F →ₐ[ℚ] ℂ)) : ℂ :=
  if good z.1.val z.2.1 z.2.2 then z.2.2 (lift z.1.val z.2.1) else 0
