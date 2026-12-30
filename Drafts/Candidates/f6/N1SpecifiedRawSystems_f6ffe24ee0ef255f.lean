import Q484.Tensor.ProbeFlatModel
import Q484.Spectral.N6OfOrdinary
import Q484.Tensor.ProbeNormalSelector
import Q484.Perimeter.Scalar

open Q484.Perimeter Q484.Spectral Q484.Tensor
open scoped Classical

theorem Q484.Perimeter.n1SpecifiedRawSystems : open Q484.Perimeter Q484.Spectral Q484.Tensor in
open scoped Classical in
(∀ (raw : ProbeGlobalCost), (probeEuclideanTarget raw).ordinary →
  ∀ (S : Type) [Fintype S] (p : S → ℂ), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem ℂ S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
          raw S (fun i => ((p i).re, (p i).im)) D V = t * (Real.log (Q.value D V) / Real.log 2)) := by
  intro raw hr S _ p hp hd
  obtain ⟨i,j,hij⟩ := hd
  have ne : p i ≠ p j := dist_pos.mp hij
  letI : Nontrivial S := ⟨i,j,fun e => ne (congrArg p e)⟩
  let x : S → ℝ × ℝ := fun k => ((p k).re, (p k).im)
  have hx : Function.Injective x := by
    intro k l h
    exact hp (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have he : dist (p i) (p j) = cartesianLength (x i) (x j) := by
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
    simp only [x, Complex.sub_re, Complex.sub_im, sq]
  rw [he] at hij
  obtain ⟨Q,t,ht,hv⟩ := (n6OfOrdinary hr).positive S x hx ⟨i,j,hij⟩
  let G : Scalar.OrdinarySystem ℂ S := ⟨Q.value,Q.unit,Q.mono,Q.mult⟩
  refine ⟨t,ht,G,?_,?_⟩
  · have h := probe_univ_diagonal_value Q (Fin 2)
    rw [Fintype.card_fin,Nat.cast_ofNat] at h
    exact h
  · intro D _ V hn
    exact hv D V hn
