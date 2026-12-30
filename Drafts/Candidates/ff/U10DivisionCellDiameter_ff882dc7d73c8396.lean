import Q484.MixedFull.SignedSample
import Q484.MixedFull.RestoreBox

namespace Q484.Mixed

theorem u10DivisionCellDiameter :
open Q484.Mixed Q484.Arch Q484.TraceNext Q484.Smooth Q484.Corners in
∀ {α β : Type} {d N J width R : ℕ} [NeZero N]
    (hw : 0 < width) (hr : 0 < R) (hn : width * R ^ 40 ≤ N),
    let cell := fun (_ : α × β) (x : JetIndex d J × (Fin d → Fin N)) => Q484.Arch.frequencyBox width R x
    0 < 3 * (width * R ^ 40) ∧
    (∀ r x y, cell r x = cell r y → ∀ j,
      (Q484.Arch.frequency (N := N) (fun i : JetIndex d J => i.val) x j -
       Q484.Arch.frequency (N := N) (fun i : JetIndex d J => i.val) y j).natAbs ≤ 3 * (width * R ^ 40)) ∧
    ∀ (r : α × β) (x : JetIndex d J × Multiplicative (Fin d → ZMod N)) (j : Fin d),
      Q484.Arch.frequency (N := N) (fun i : JetIndex d J => i.val)
        (x.1, frequencyEquiv _ (divisionQ_bijective (N := N) (d := d) r) x.2) j =
      singleFreq (divisionQ r) x j := by
  intro α β d N J width R _ hw hr hn cell
  refine ⟨by positivity, ?_, ?_⟩
  · intro r x y h j
    have he := congrArg Prod.fst h
    change x.1 = y.1 at he
    have ha : Q484.Arch.axisLabel width R (x.2 j) = Q484.Arch.axisLabel width R (y.2 j) :=
      congrFun (congrArg Prod.snd h) j
    have hx := (Q484.Arch.axis_partition hw hr hn).2.1 _ _ ha
    have hy := (Q484.Arch.axis_partition hw hr hn).2.1 _ _ ha.symm
    unfold Q484.Arch.frequency
    rw [he]
    omega
  · intro r x j
    change ((divisionQ r x.2 j).val : ℤ) + ((N * x.1.val j : ℕ) : ℤ) =
      ((divisionQ r x.2 j).val : ℤ) + (N : ℤ) * (x.1.val j : ℤ)
    rw [Nat.cast_mul]

end Q484.Mixed
