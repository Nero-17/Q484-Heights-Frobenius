import Q484.MixedFull.PhysicalFrequency
namespace Q484.Mixed
open Q484.CompareFull Q484.Smooth Q484.Arch MvPolynomial
open scoped Classical Matrix NumberField
variable {G K β V : Type} [Field K] [Fintype G] [DecidableEq G]
  {d J m k N : ℕ}

theorem u10PhysicalBadRows [CharZero K] [Group G] [NeZero N]
    [Fintype β] [DecidableEq β] (σ : K →+* ℂ)
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (U : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (r : Fin k × β) (u : BoundedFrequency d m)
    (hJ : 0 < J) (A : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    {Y : Type} [DecidableEq Y] (re : G ≃ Y) (rows : Finset Y) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g, re g ∉ rows → ∀ α : Fin d → ℕ, ∀ ha : jetDegree α < J,
      ‖σ (A (⟨α,ha⟩,g) (⟨0,by simpa [jetDegree] using hJ⟩,g)) -
        stationJetCoeff
          (fun y => σ (globalShiftChar (χ r) (q r) (hq r)
            (fun i => -(u.val i : ZMod N)) y : K))
          (fun _ => U r.1 *ᵥ (fun i => -(u.val i : ℂ))) g α‖ ≤ ε) :
    let bad := rows.map re.symm.toEmbedding
    let deleted := Fintype.card (JetIndex d J) * rows.card
    (Finset.univ (α := JetIndex d J) ×ˢ rows).card = deleted ∧
    (∀ i : JetIndex d J × G, (i.1, re i.2) ∉ (Finset.univ ×ˢ rows) ↔ i.2 ∉ bad) ∧
    ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (physicalize hJ A).map σ = frequencyIdeal σ χ q hq (fun a => U a.1) J r u + L + E ∧
      L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro bad deleted
  have mem : ∀ g : G, g ∈ bad ↔ re g ∈ rows := by
    intro g
    constructor
    · intro hg
      obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp hg
      change re.symm y = g at eq
      rw [← eq, re.apply_symm_apply]
      exact hy
    · intro hg
      exact Finset.mem_map.mpr ⟨re g,hg,re.symm_apply_apply g⟩
  refine ⟨by simp [deleted], ?_, ?_⟩
  · intro i
    simp only [Finset.mem_product, Finset.mem_univ, true_and, mem]
  · obtain ⟨L,E,eq,rank,err⟩ := physical_frequency σ χ q hq U r u hJ A bad hε
      (fun g hg => h g (mt (mem g).mpr hg))
    exact ⟨L,E,eq,by simpa [bad,deleted] using rank,err⟩

end Q484.Mixed
