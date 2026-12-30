import JV10ShiftWord1720

namespace Q484.Tensor

theorem ambientCorrectionStation25 {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E]
    (box : Submodule K E) (coupling : Bool → Module.End K E)
    (shift : Register → Shift → Module.End K E)
    (hc : ∀ b, ∀ x ∈ box, coupling b x ∈ box)
    (hs : ∀ r a, ∀ x ∈ box, shift r a x ∈ box)
    (R s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K)
    (correction : Fin s → Module.End K E) :
    ∃ term : ∀ i, Option (Fin (count i)) → (box →ₗ[K] E),
      (∀ i, term i none = (correction i).comp box.subtype) ∧
      (∀ i j, term i (some j) = box.subtype.comp
        (weight i j • boxWord1712 box
          (fun b => restrictBox1720 box (coupling b) (hc b))
          (fun r a => restrictBox1720 box (shift r a) (hs r a)) (word i j))) ∧
      (∀ i (x : box), (∑ j, term i j) x =
        correction i (box.subtype x) + ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (box.subtype x)) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * R + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * R + 1)^s := by
  classical
  obtain ⟨inside, _, hinside, hsize, htotal⟩ := boxWordStation1712 box
    (fun b => restrictBox1720 box (coupling b) (hc b))
    (fun r a => restrictBox1720 box (shift r a) (hs r a))
    R s count hn word weight (fun _ => 0)
  let term : ∀ i, Option (Fin (count i)) → (box →ₗ[K] E) :=
    fun i j => j.elim ((correction i).comp box.subtype)
      (fun k => box.subtype.comp (inside i (some k)))
  refine ⟨term, fun _ => rfl, ?_, ?_, hsize, htotal⟩
  · intro i j
    exact congrArg (fun f : Module.End K box => box.subtype.comp f) (hinside i j)
  · intro i x
    rw [Fintype.sum_option, LinearMap.add_apply, LinearMap.sum_apply]
    refine congrArg (correction i (box.subtype x) + ·) (Finset.sum_congr rfl ?_)
    intro j _
    change box.subtype (inside i (some j) x) = _
    rw [hinside, LinearMap.smul_apply, map_smul, embedWord1720 box coupling shift hc hs]

end Q484.Tensor
