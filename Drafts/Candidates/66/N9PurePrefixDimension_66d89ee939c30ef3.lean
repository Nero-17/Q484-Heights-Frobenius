import Mathlib

open TopologicalSpace Topology
open scoped ENat

theorem Q484.Local.n9PurePrefixDimension : ∀ {X H : Type} [TopologicalSpace X] (cut : H → Set X) (W : Set X) (a : ℕ)
    (fs : List H) (Z : Set X),
    let V := fun p : List H => p.foldl (fun Y f => Y ∩ cut f) W
    let Pure := fun (Y : Set X) (d : ℕ) =>
      topologicalKrullDim Y = d ∧
      ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = d
    fs.length ≤ a →
    Z = V fs →
    topologicalKrullDim Z ≤ 0 →
    (W.Nonempty → Pure W a) →
    (∀ (p q : List H) (f : H), fs = p ++ (f :: q) →
      topologicalKrullDim (V (p ++ [f])) < topologicalKrullDim (V p)) →
    (∀ (p q : List H) (f : H) (d : ℕ), fs = p ++ (f :: q) →
      Pure (V p) (d + 1) → (V (p ++ [f])).Nonempty →
      ∀ C ∈ irreducibleComponents (V (p ++ [f])), (d : WithBot ENat) ≤ topologicalKrullDim C) →
    (∀ (p q : List H), fs = p ++ q → (V p).Nonempty → Pure (V p) (a - p.length)) ∧
    (Z.Nonempty → fs.length = a) ∧
    (Z = ∅ → ∀ x : X, x ∈ W → (∀ f ∈ fs, x ∈ cut f) → False) ∧
    (a = 0 → fs = [] ∧ Z = W) := by
  intro X H inst cut W a fs Z V Pure len hz dz initial drop lower
  have dimPred {d : WithBot ℕ∞} {u : ℕ} (h : d < ((u+1 : ℕ) : WithBot ℕ∞)) :
      d ≤ (u : WithBot ℕ∞) := by
    by_cases hd : d = ⊥
    · exact hd.le.trans bot_le
    obtain ⟨m,rfl⟩ := WithBot.ne_bot_iff_exists.mp hd
    have hm : m < ((u+1 : ℕ) : ℕ∞) := WithBot.coe_lt_coe.mp h
    change (↑m : WithBot ℕ∞) ≤ ↑(u : ℕ∞)
    apply WithBot.coe_le_coe.mpr
    change m ≤ (u : ℕ∞)
    cases m using ENat.recTopCoe with
    | top => exact (not_top_lt hm).elim
    | coe n => exact ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hm))
  have step (p : List H) (f : H) : V (p ++ [f]) = V p ∩ cut f := by
    simp [V, List.foldl_append]
  have pref : ∀ (p q : List H), fs = p ++ q → (V p).Nonempty → Pure (V p) (a - p.length) := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro q _ h
      simpa only [V, List.foldl_nil, List.length_nil, Nat.sub_zero] using initial h
    | append_singleton p f ih =>
      intro q eq hn
      have split : fs = p ++ (f :: q) := by simpa using eq
      have lp : p.length < a := by
        have bound := len
        rw [split, List.length_append, List.length_cons] at bound
        omega
      have prior : (V p).Nonempty := by
        rw [step] at hn
        obtain ⟨x,hx⟩ := hn
        exact ⟨x,hx.1⟩
      let d := a - (p ++ [f]).length
      have hd : a - p.length = d + 1 := by
        simp only [d, List.length_append, List.length_cons, List.length_nil]
        omega
      have hp := ih (f :: q) split prior
      rw [hd] at hp
      have lt := drop p q f split
      rw [hp.1] at lt
      have ub := dimPred lt
      have lb := lower p q f d split hp hn
      obtain ⟨x,hx⟩ := hn
      let z : V (p ++ [f]) := ⟨x,hx⟩
      refine ⟨le_antisymm ub ?_, ?_⟩
      · exact (lb _ (irreducibleComponent_mem_irreducibleComponents z)).trans
          (topologicalKrullDim_subspace_le _ _)
      · intro C hc
        exact le_antisymm ((topologicalKrullDim_subspace_le _ C).trans ub) (lb C hc)
  refine ⟨pref, ?_, ?_, ?_⟩
  · intro hn
    rw [hz] at hn dz
    have h := (pref fs [] (by simp) hn).1
    rw [h] at dz
    have le : (↑(a - fs.length) : ℕ∞) ≤ (↑(0 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp dz
    have := ENat.natCast_le_natCast.mp le
    omega
  · intro he x hx hall
    have mem : ∀ (p : List H) (Y : Set X), x ∈ Y → (∀ f ∈ p, x ∈ cut f) →
        x ∈ p.foldl (fun Y f => Y ∩ cut f) Y := by
      intro p
      induction p with
      | nil => exact fun _ h _ => h
      | cons f p ih =>
        intro Y hy hf
        exact ih (Y ∩ cut f) ⟨hy,hf f (by simp)⟩ (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    have hm : x ∈ Z := by rw [hz]; exact mem fs W hx hall
    rw [he] at hm
    exact hm
  · intro ha
    have hfs : fs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨hfs, by simpa [V,hfs] using hz⟩
