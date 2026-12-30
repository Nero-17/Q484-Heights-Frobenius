import EarlyN5MaskWord132
import EarlyN5WeightedError136
import Q484.Smooth.WordLocal

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5SharedBits149 {X Ξ K : Type} [Fintype X] [DecidableEq X] [Field K]
    {s k : ℕ} (m n err : ℕ) (R₀ tol B : ℝ) (r : Fin s → ℕ)
    (d : Fin s × Bool → ℕ → Fin k → ℤ)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin s × Bool → ℤ → List Ξ)
    (hd : ∀ t, ∀ a ∈ Finset.range (2*n+1), ∀ j p, (Q484.Smooth.digitFactor m (d t a j) j p).natAbs ≤ m)
    (hfreq : ∀ t, ∀ a ∈ Finset.range (2*n+1),
      digits t ((2 : ℤ)^(r t.1) * Q484.Smooth.kernelFreq n a) =
        (Q484.Smooth.digitLetters m (d t a)).map (encode t))
    (τ : K →+* ℂ) (Z : Ξ → Matrix X X K) (T : Ξ → Matrix X X ℂ)
    (C : Bool → Fin s × Bool → Matrix X X ℂ)
    (physical : ∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = T j + L + E ∧
      L.rank ≤ err ∧ (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol)
    (price : (err : ℝ) * R₀^3 ≤ Fintype.card X) :
    ∃ L E : Ξ → Matrix X X ℂ,
      (∀ i l, Q484.Smooth.boundedLetter m l → let j := encode i l
        (Z j).map τ = T j + L j + E j ∧ (L j).rank ≤ err ∧
        (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ∀ z : Fin s → Bool,
      let bits := fun j : Fin s => z j.rev
      let tag := fun j : Fin s => (j,bits j)
      let digitsOf := fun j => digits (tag j)
      let correction := fun b j => C b (tag j)
      let word := fun (i : Fin s) (a : ℕ) => digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)
      let p := List.ofFn (fun j : Fin s => j.rev)
      let w := fun i a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (bits i)
      (∀ i, ∀ a ∈ Finset.range (2*n+1), ∀ j ∈ word i a, ∀ x y, ‖E j x y‖ ≤ tol + tol) ∧
      ∀ R : ℕ, 0 < R → (R : ℝ) ≤ R₀ →
      ((p.map (fun i => correction false i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map (fun j => (Z j).map τ - E j)).prod)).prod -
        (p.map (fun i => correction true i + ∑ a ∈ Finset.range (2*n+1),
        w i a • ((word i a).map T).prod)).prod).rank ≤
      (p.map (fun i => (correction false i - correction true i).rank +
        (2*n+1) * (k * (3 * 2^k) * (Fintype.card X / R^3)))).sum := by
  classical
  have all : ∀ j, ∃ L E : Matrix X X ℂ,
      (∃ i l, Q484.Smooth.boundedLetter m l ∧ encode i l = j) →
      (Z j).map τ = T j + L + E ∧ L.rank ≤ err ∧
      (∀ x y, ‖T j x y‖ ≤ B) ∧ ∀ x y, ‖E x y‖ ≤ tol + tol := by
    intro j
    by_cases hj : ∃ i l, Q484.Smooth.boundedLetter m l ∧ encode i l = j
    · obtain ⟨i,l,hl,rfl⟩ := hj
      obtain ⟨L,E,h⟩ := physical i l hl
      exact ⟨L,E,fun _ => h⟩
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose L E h using all
  refine ⟨L,E,fun i l hl => h _ ⟨i,l,hl,rfl⟩,?_⟩
  intro z bits tag digitsOf correction word p w
  have q : ∀ i, ∀ a ∈ Finset.range (2*n+1),
      ∀ j ∈ (Q484.Smooth.digitLetters m (d (tag i) a)).map (encode (tag i)),
        ((Z j).map τ - E j - T j).rank ≤ err ∧ ∀ x y, ‖E j x y‖ ≤ tol + tol := by
    intro i a ha j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hz,hr,_,he⟩ := h _ ⟨tag i,l,Q484.Smooth.digitLetters_bounded (d (tag i) a) (hd (tag i) a ha) l hl,rfl⟩
    rw [hz, add_sub_cancel_right, add_sub_cancel_left]
    exact ⟨hr,he⟩
  refine ⟨(earlyN5MaskWord132 m n r (fun i => d (tag i)) (fun i => encode (tag i)) digitsOf (fun i => hfreq (tag i)) τ Z id E T (tol+tol)
    correction (fun _ => err) q).1,?_⟩
  intro R hR hle
  have hb : err ≤ Fintype.card X / R^3 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hR 3)).mpr
    have hr := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg R) hle 3)
      (Nat.cast_nonneg err)).trans price
    exact_mod_cast hr
  apply earlyN5WeightedError136 (k := k) n R r digitsOf τ Z E T correction bits
  exact (earlyN5MaskWord132 m n r (fun i => d (tag i)) (fun i => encode (tag i)) digitsOf (fun i => hfreq (tag i)) τ Z id E T (tol+tol)
    correction (fun _ => Fintype.card X / R^3)
    (fun i a ha j hj => ⟨(q i a ha j hj).1.trans hb,(q i a ha j hj).2⟩)).2

end Q484.Compression.BoxInputs
