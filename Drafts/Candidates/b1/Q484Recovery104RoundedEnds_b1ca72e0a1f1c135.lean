import Q484.Smooth.RoundMatrix
import Q484.Smooth.Relative

namespace Q484.Compression
open Q484.Smooth
open scoped NumberField
set_option maxHeartbeats 3500000

theorem recovery104RoundedEnds {X K : Type} [Fintype X] [DecidableEq X]
    [Field K] [NumberField K] (N s m H bits : ℕ)
    (ι : K →+* ℂ) (ii : K) (hii : ι ii = Complex.I) (b : Bool)
    (original : Bool → Fin (m*s) × Bool → Matrix X X ℂ)
    (fixedRound : (K →+* ℂ) → Bool → Fin (m*s) × Bool → Matrix X X ℂ)
    (charge : Fin (m*s) × Bool → Bool → X → X → ℝ)
    (out : Matrix (sliceEndpoint H m N s) X ℂ)
    (input : Matrix X (sliceEndpoint H m N s) ℂ)
    (M δ R : ℝ) (hM : 1 ≤ M)
    (ho : ∀ a x, ‖out a x‖ ≤ R) (hi : ∀ x a, ‖input x a‖ ≤ R)
    (actual : ∀ t c x y, ‖original c t x y - fixedRound ι c t x y‖ ≤ charge t c x y)
    (hc : ∀ t c x y, charge t c x y ≤ δ)
    (hp : ∀ t c x y, ‖original c t x y‖ + δ ≤ M) :
    let rounded := fun z : sliceWords m s =>
      ((List.ofFn (fun j : Fin (m*s) => j.rev)).map (fun i => fixedRound ι b (i,z i))).prod
    (∀ z i j, ‖rounded z i j‖ ≤ (Fintype.card X : ℝ)^(m*s) * M^(m*s)) ∧
    ∃ (L : Matrix (sliceEndpoint H m N s) X K) (T : Matrix X (sliceEndpoint H m N s) K)
      (D : Ideal (𝓞 K)), D = Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (bits : ℝ) * Real.log 2 ∧
      (∀ a i, IdealClears D (L a i) ∧ ‖(L.map ι) a i - out a i‖ ≤ 2 / (2 : ℝ)^bits) ∧
      (∀ i a, IdealClears D (T i a) ∧ ‖(T.map ι) i a - input i a‖ ≤ 2 / (2 : ℝ)^bits) := by
  intro rounded
  constructor
  · intro z i j
    have hm : 0 ≤ M := zero_le_one.trans hM
    have letter (k : Fin (m*s)) (u v : X) : ‖fixedRound ι b (k,z k) u v‖ ≤ M := by
      have he := (actual (k,z k) b u v).trans (hc (k,z k) b u v)
      rw [norm_sub_rev] at he
      calc
        _ = ‖original b (k,z k) u v + (fixedRound ι b (k,z k) u v - original b (k,z k) u v)‖ := by
          rw [add_comm, sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans ((add_le_add le_rfl he).trans (hp (k,z k) b u v))
    have chain (l : List (Fin (m*s))) (u v : X) :
        ‖(l.map (fun k => fixedRound ι b (k,z k))).prod u v‖ ≤
          (Fintype.card X : ℝ)^l.length * M^l.length := by
      induction l generalizing u with
      | nil =>
        by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
      | cons k l ih =>
        rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _a : X, M * ((Fintype.card X : ℝ)^l.length * M^l.length) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            exact mul_le_mul (letter k u a) (ih a) (norm_nonneg _) hm
          _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, List.length_cons, pow_succ]
            ring
    simpa only [rounded, List.length_ofFn] using chain (List.ofFn (fun j : Fin (m*s) => j.rev)) i j
  · obtain ⟨L,T,D,hD,hne,hn,hL,hT,_,_⟩ := gaussianDyadicRoundMatrix ι ii hii bits out input ho hi
    refine ⟨L,T,D,hD,hne,hn,?_,?_⟩
    · intro a i
      refine ⟨(hL a i).1, ?_⟩
      rw [norm_sub_rev]
      exact (hL a i).2
    · intro i a
      refine ⟨(hT i a).1, ?_⟩
      rw [norm_sub_rev]
      exact (hT i a).2

end Q484.Compression
