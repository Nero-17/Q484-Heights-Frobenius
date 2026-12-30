import EarlyN5SignedGridLift47
import EarlyN5StationBudget48

namespace Q484.Compression

set_option maxHeartbeats 1600000 in
theorem earlyN5SignedStation50 (signed : ∀ (loss : ∀ {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (origin : W → I → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (i : I) (u : ℤ) (R : ℝ) (hR : 1 ≤ R)
    (frequency : 4 * |(u : ℝ)| * R^19 ≤ (N : ℝ)),
    let f : I → ℤ := fun j => if j = i then u else 0
    4 * R^19 * ((Q484.Corners.globalMatrix N origin (-f) 1 -
      Q484.Smooth.blockShiftLetter N W f).rank : ℝ) ≤
      (Fintype.card (W × (I → Fin N)) : ℝ))
    {T Y W X : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] [Fintype X]
    (N k s n : ℕ) [NeZero N] (R : ℝ) (hR : 1 ≤ R)
    (hn : 2 * (n : ℝ) ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (origin : W → Fin k → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (e : (T × Y × W × (Fin k → Fin N)) ≃ X)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [DecidableEq X]
    (basis : Module.Basis X ℂ V) (box : Submodule ℂ V),
    (s = 0 → ¬ ∃ r : ℕ, r < s) ∧
    ∀ r : ℕ, r < s → ∀ z : ℤ, -(n : ℤ) ≤ z → z ≤ n → ∀ i : Fin k,
      let f : Fin k → ℤ := fun j => if j = i then (2 : ℤ)^r * z else 0
      let A := Q484.Compression.registerShift T (Q484.Compression.registerShift Y
        (Q484.Corners.globalMatrix N origin (-f) 1))
      let B := Q484.Compression.registerShift T (Q484.Compression.registerShift Y
        (Q484.Smooth.blockShiftLetter N W f))
      ∀ (P Q : Module.End ℂ V) (p q : Module.End ℂ box),
        (∀ a b, basis.repr (P (basis (e b))) (e a) = A a b) →
        (∀ a b, basis.repr (Q (basis (e b))) (e a) = B a b) →
        (∀ x : box, box.subtype (p x) = P (box.subtype x)) →
        (∀ x : box, box.subtype (q x) = Q (box.subtype x)) →
        (LinearMap.toMatrix basis basis P - LinearMap.toMatrix basis basis Q).rank =
          ((A - B).reindex e e).rank ∧
        ((LinearMap.toMatrix basis basis P - LinearMap.toMatrix basis basis Q).rank : ℝ) ≤
          (1 / R^18) * (Fintype.card X : ℝ) ∧
        (Module.finrank ℂ (LinearMap.range (p - q)) : ℝ) ≤
          (1 / R^18) * (Fintype.card X : ℝ))
    (stationBound : ∀ {I X V L : Type} [Fintype I] [Fintype X] [DecidableEq X]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : I ≃ X) (basis : Module.Basis X ℂ V) (s k : ℕ)
    (P Q : Fin s → L → Module.End ℂ V) (C D : Fin s → Module.End ℂ V)
    (A B : Fin s → L → Matrix I I ℂ)
    (left : ∀ j l x y, basis.repr (P j l (basis (e y))) (e x) = A j l x y)
    (right : ∀ j l x y, basis.repr (Q j l (basis (e y))) (e x) = B j l x y)
    (terms : Fin s → List (ℂ × List L)) (R : ℝ) (hR : 1 ≤ R)
    (correction : Fin s → ℝ)
    (hc : ∀ j, (Module.finrank ℂ (LinearMap.range (C j - D j)) : ℝ) ≤
      correction j * (Fintype.card X : ℝ))
    (hl : ∀ j l, ((A j l - B j l).rank : ℝ) ≤ (1 / R^18) * (Fintype.card I : ℝ))
    (hn : ∀ j, ((terms j).length : ℝ) ≤ 3 * R)
    (hw : ∀ j, ∀ t ∈ terms j, t.2.length ≤ k * (3 * 2^k)), ∀ j, (((Q484.Compression.station (fun l => LinearMap.toMatrix basis basis (P j l)) (terms j) +
      LinearMap.toMatrix basis basis (C j)) -
      (Q484.Compression.station (fun l => LinearMap.toMatrix basis basis (Q j l)) (terms j) +
      LinearMap.toMatrix basis basis (D j))).rank : ℝ) ≤
      (correction j + 3 * R * ((k * (3 * 2^k) : ℕ) * (1 / R^18 : ℝ))) *
        (Fintype.card X : ℝ))
    (loss : ∀ {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (origin : W → I → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (i : I) (u : ℤ) (R : ℝ) (hR : 1 ≤ R)
    (frequency : 4 * |(u : ℝ)| * R^19 ≤ (N : ℝ)),
    let f : I → ℤ := fun j => if j = i then u else 0
    4 * R^19 * ((Q484.Corners.globalMatrix N origin (-f) 1 -
      Q484.Smooth.blockShiftLetter N W f).rank : ℝ) ≤
      (Fintype.card (W × (I → Fin N)) : ℝ))
    {T Y W X : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] [Fintype X]
    (N k s n : ℕ) [NeZero N] (R : ℝ) (hR : 1 ≤ R)
    (hn : 2 * (n : ℝ) ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊)
    (origin : W → Fin k → ℤ)
    (disjoint : Function.Injective (Q484.Corners.boxPosition (N := N) origin))
    (e : (T × Y × W × (Fin k → Fin N)) ≃ X)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [DecidableEq X]
    (basis : Module.Basis X ℂ V) {L : Type} (count : ℕ)
    (P Q : Fin count → L → Module.End ℂ V) (C D : Fin count → Module.End ℂ V)
    (A B : Fin count → L → Matrix (T × Y × W × (Fin k → Fin N)) (T × Y × W × (Fin k → Fin N)) ℂ)
    (left : ∀ j l x y, basis.repr (P j l (basis (e y))) (e x) = A j l x y)
    (right : ∀ j l x y, basis.repr (Q j l (basis (e y))) (e x) = B j l x y)
    (shift : Fin count → L → Prop)
    (indices : ∀ j l, shift j l → ∃ r : ℕ, r < s ∧ ∃ z : ℤ, -(n : ℤ) ≤ z ∧ z ≤ n ∧
      ∃ i : Fin k, let f : Fin k → ℤ := fun a => if a = i then (2 : ℤ)^r * z else 0; A j l = Q484.Compression.registerShift T (Q484.Compression.registerShift Y
                    (Q484.Corners.globalMatrix N origin (-f) 1)) ∧
                  B j l = Q484.Compression.registerShift T (Q484.Compression.registerShift Y
                    (Q484.Smooth.blockShiftLetter N W f)))
    (other : ∀ j l, ¬ shift j l → ((A j l - B j l).rank : ℝ) ≤
      (1 / R^18) * (Fintype.card (T × Y × W × (Fin k → Fin N)) : ℝ))
    (terms : Fin count → List (ℂ × List L)) (correction : Fin count → ℝ)
    (hc : ∀ j, (Module.finrank ℂ (LinearMap.range (C j - D j)) : ℝ) ≤
      correction j * (Fintype.card X : ℝ))
    (hcount : ∀ j, ((terms j).length : ℝ) ≤ 3 * R)
    (hw : ∀ j, ∀ t ∈ terms j, t.2.length ≤ k * (3 * 2^k)) :
    ∀ j, (((Q484.Compression.station (fun l => LinearMap.toMatrix basis basis (P j l)) (terms j) +
      LinearMap.toMatrix basis basis (C j)) -
      (Q484.Compression.station (fun l => LinearMap.toMatrix basis basis (Q j l)) (terms j) +
      LinearMap.toMatrix basis basis (D j))).rank : ℝ) ≤
      (correction j + 3 * R * ((k * (3 * 2^k) : ℕ) * (1 / R^18 : ℝ))) *
        (Fintype.card X : ℝ) := by
  refine stationBound e basis count k P Q C D A B left right terms R hR correction hc ?_ hcount hw
  intro j l
  by_cases h : shift j l
  · obtain ⟨r, hr, z, hlo, hhi, i, ha, hb⟩ := indices j l h
    have S := (signed loss N k s n R hR hn hs origin disjoint e basis ⊤).2 r hr z hlo hhi i
      (P j l) (Q j l)
      (((P j l).comp (⊤ : Submodule ℂ V).subtype).codRestrict ⊤ (fun _ => Submodule.mem_top))
      (((Q j l).comp (⊤ : Submodule ℂ V).subtype).codRestrict ⊤ (fun _ => Submodule.mem_top))
      (by rw [← ha]; exact left j l) (by rw [← hb]; exact right j l)
      (fun _ => rfl) (fun _ => rfl)
    have hfull := S.2.1
    rw [S.1, Matrix.rank_reindex, ← Fintype.card_congr e] at hfull
    rw [ha, hb]
    exact hfull
  · exact other j l h

end Q484.Compression
