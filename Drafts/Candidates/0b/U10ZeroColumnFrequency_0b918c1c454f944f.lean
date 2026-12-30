import Q484.MixedFull.PhysicalFrequency
import Q484.Arch.JetOperator

namespace Q484.Mixed
open Q484.CompareFull Q484.Smooth Q484.Arch MvPolynomial
open scoped Classical Matrix NumberField
variable {G K β V : Type} [Field K] [Fintype G] [DecidableEq G]
  {d J m k N : ℕ}

theorem u10ZeroColumnFrequency [CharZero K] [Group G] [NeZero N]
    [Fintype β] [DecidableEq β] (σ : K →+* ℂ)
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (U : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (r : Fin k × β) (u : BoundedFrequency d m)
    (hJ : 0 < J) (A : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (bad : Finset G) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (Fin d → ℕ)) (hz : 0 ∈ S)
    (hs : ∀ α : Fin d → ℕ, jetDegree α < J → α ∈ S)
    (coeff : G → (Fin d → ℕ) → K) (phase : G → ℂ) (dir : G → Fin d → ℂ)
    (hcol : ∀ g ∉ bad, ∀ α : Fin d → ℕ, ∀ ha : jetDegree α < J,
      A (⟨α,ha⟩,g) (⟨0,by simpa [jetDegree] using hJ⟩,g) = coeff g α)
    (hp : ∀ g ∉ bad, phase g = σ (globalShiftChar (χ r) (q r) (hq r)
      (fun i => -(u.val i : ZMod N)) g : K))
    (hd : ∀ g ∉ bad, dir g = U r.1 *ᵥ (fun i => -(u.val i : ℂ)))
    (hop : ∀ g ∉ bad,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (fun α => σ (coeff g α))) -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (stationJetCoeff phase dir g))‖ ≤ ε) :
    ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (physicalize hJ A).map σ = frequencyIdeal σ χ q hq (fun a => U a.1) J r u + L + E ∧
      L.rank ≤ Fintype.card (JetIndex d J) * bad.card ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  apply physical_frequency σ χ q hq U r u hJ A bad hε
  intro g hg α ha
  let i : ↥S := ⟨α,hs α ha⟩
  let j : ↥S := ⟨0,hz⟩
  let M := jetMulMatrix S (fun γ => σ (coeff g γ)) - jetMulMatrix S (stationJetCoeff phase dir g)
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) M
  let x := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have ht : ‖T‖ ≤ ε := by
    unfold T M
    rw [map_sub]
    exact hop g hg
  have hx : ‖x‖ = 1 := by simp [x]
  have he := (PiLp.norm_apply_le (T x) i).trans (T.le_opNorm x)
  rw [hx, mul_one] at he
  have he' := he.trans ht
  unfold T x at he'
  rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one] at he'
  change ‖M i j‖ ≤ ε at he'
  have hzero : (0 : Fin d → ℕ) ≤ α := fun _ => Nat.zero_le _
  simp only [M, Matrix.sub_apply, jetMulMatrix, Matrix.of_apply, i, j, if_pos hzero,
    tsub_zero, stationJetCoeff, hp g hg, hd g hg] at he'
  rw [hcol g hg α ha]
  exact he'

end Q484.Mixed
