import Q484.JointCrystal.Entry75JinActualRows
import Q484.JointCrystal.Entry75JinShiftedAll

namespace Q484.HeightGrid
open Q484.Smooth Q484.Katz Q484.Tensor Q484.Crystal Q484.Readout Q484.Local MvPolynomial
open scoped Classical

theorem entry75JinAllActualRows {F G W V U Atom Term : Type} [Field F] [Fintype G]
    {L : W → Type} [∀ v, NormedField (L v)] [∀ v, IsUltrametricDist (L v)]
    (g : ∀ v, F →+* L v) (pt : ∀ v, V → L v)
    (p cut d J : ℕ) (R recvHeight P : ℝ)
    (pure : G → Atom → F) (approx : G → Atom → MvPolynomial V F)
    (shift : W → Equiv.Perm G)
    (support : U → (Fin d → ℕ) → Finset Term)
    (coeff : U → (Fin d → ℕ) → Term → F)
    (words : U → (Fin d → ℕ) → Term → List Atom)
    (rows : ∃ except : W → U → Finset G,
      (∀ v u y, y ∉ except v u → ∀ w, localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
        (g v (pure y w)) (eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
      ∀ j : ℕ,
        let deleted := Fintype.card (JetIndex d j) * (Fintype.card G / ⌊R⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d j) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d j × G))
    (price : (2:ℝ)^recvHeight * (((p:ℝ)^2)⁻¹)^(cut+1) ≤ (2:ℝ)^(-40*P))
    (hc : ∀ v u (k : Fin d → ℕ), (∑ i, k i) ≤ J → ∀ t ∈ support u k, ‖g v (coeff u k t)‖ ≤ (2:ℝ)^recvHeight) :
    ∃ except : W → U → Finset G,
      let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
      (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
      (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d J × G) ∧
      (∀ v u y, y ∉ except v u → ∀ w, localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
        (g v (pure y w)) (eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
      ∀ v u y, y ∉ except v u → ∀ (k : Fin d → ℕ), (∑ i, k i) ≤ J →
        localPair ((2:ℝ)^recvHeight) ((2:ℝ)^(-40*P))
          (g v (entry77Expand (support u k) (coeff u k) (words u k) (pure y)))
          (eval (pt v) (MvPolynomial.map (g v)
            (entry77Expand (support u k) (C ∘ coeff u k) (words u k) (approx (shift v y))))) := by
  obtain ⟨except, atoms, size⟩ := rows
  refine ⟨except, (size J).1, (size J).2, atoms, ?_⟩
  intro v u y hy k hk
  exact entry77RowCut (g v) (pt v) (support u k) (coeff u k) (words u k) (pure y)
    (approx (shift v y)) (g v ∘ pure y) (g v ∘ pure y) recvHeight P ((((p:ℝ)^2)⁻¹)^(cut+1)) (by positivity)
    price (hc v u k hk) (fun _ => rfl) (atoms v u y hy) rfl

end Q484.HeightGrid
