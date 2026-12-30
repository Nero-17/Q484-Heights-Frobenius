import EarlyN5SignedStation50
import EarlyN5CouplingOther52
import EarlyN5SignedBasis49
import EarlyN5FullBasisStation49

namespace Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem earlyN5CoupledStation53 (loss : ∀ {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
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
    (basis : Module.Basis X ℂ V)
    {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ D₀ κ Register Shift : Type} {m J d₀ : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype D₀] [DecidableEq D₀] [Fintype κ] [DecidableEq κ] [∀ i, NeZero (N * q i)]
    (u : Q484.Compression.GlobalInputs Ξ X D₀ κ W k m J d₀ N full q)
    (count : ℕ)
    (P Q : Fin count → (Bool ⊕ (Register × Shift)) → Module.End ℂ V) (C D : Fin count → Module.End ℂ V)
    (A B : Fin count → (Bool ⊕ (Register × Shift)) → Matrix (T × Y × W × (Fin k → Fin N)) (T × Y × W × (Fin k → Fin N)) ℂ)
    (left : ∀ j l x y, basis.repr (P j l (basis (e y))) (e x) = A j l x y)
    (right : ∀ j l x y, basis.repr (Q j l (basis (e y))) (e x) = B j l x y)
    (tag : Fin count → Bool → Ξ)
    (nonshift : ∀ j b f, u.letter (tag j b) ≠ .inl f)
    (old fresh : Fin count → Bool → Matrix X X ℂ)
    (actual : ∀ j b, (A j (.inl b)).reindex e e =
      u.U₀ (tag j b) + fresh j b - old j b)
    (ideal : ∀ j b, (B j (.inl b)).reindex e e = fresh j b)
    (physical : ∀ j b mask, u.letter (tag j b) = .inr mask →
      ((old j b - u.U₀ (tag j b)).rank : ℝ) ≤ (1 / R^18) * (Fintype.card X : ℝ))
    (indices : ∀ j (a : Register × Shift), ∃ r : ℕ, r < s ∧ ∃ z : ℤ, -(n : ℤ) ≤ z ∧ z ≤ n ∧
      ∃ i : Fin k, let f : Fin k → ℤ := fun t => if t = i then (2 : ℤ)^r * z else 0;
        A j (.inr a) = Q484.Compression.registerShift T (Q484.Compression.registerShift Y
          (Q484.Corners.globalMatrix N origin (-f) 1)) ∧
        B j (.inr a) = Q484.Compression.registerShift T (Q484.Compression.registerShift Y
          (Q484.Smooth.blockShiftLetter N W f)))
    (terms : Fin count → List (ℂ × List (Bool ⊕ (Register × Shift)))) (correction : Fin count → ℝ)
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
  have chooseMask (j : Fin count) (b : Bool) : ∃ mask, u.letter (tag j b) = .inr mask := by
    cases h : u.letter (tag j b) with
    | inl f => exact (nonshift j b f h).elim
    | inr mask => exact ⟨mask, rfl⟩
  choose mask hmask using chooseMask
  refine earlyN5SignedStation50 (@Q484.Unnumbered20.earlyN5SignedBasis49)
    (@earlyN5FullBasisStation49) loss N k s n R hR hn hs origin disjoint e basis count
    P Q C D A B left right
    (fun _ => Sum.elim (fun _ : Bool => False) (fun _ : Register × Shift => True))
    ?_ (earlyN5CouplingOther52 u e count R tag mask hmask old fresh A B actual ideal
      (fun j b => physical j b (mask j b))) terms correction hc hcount hw
  intro j l h
  cases l with
  | inl b => exact False.elim h
  | inr a => exact indices j a

end Q484.Compression
