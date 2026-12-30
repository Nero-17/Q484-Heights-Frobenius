import Q484.Perimeter.Canonical
import Q484.Perimeter.FlatPair
import Q484.Perimeter.Scalar
import Q484.Spectral.FlatCost

open Q484.Spectral Q484.Perimeter Q484.Tensor
open scoped Classical

theorem Q484.Perimeter.n1RawWireCollapse : open scoped Classical in
∀ (raw : Q484.Tensor.ProbeGlobalCost), (Q484.Tensor.probeEuclideanTarget raw).ordinary →
  (∀ a b : ℂ, a ≠ b →
    raw (Fin 2) (fun i : Fin 2 => (((![a,b] : Fin 2 → ℂ) i).re, ((![a,b] : Fin 2 → ℂ) i).im))
      (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
      (Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b) ∧
  (∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → ℂ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    raw S (fun i => ((p i).re, (p i).im)) D V = 0) := by
  intro raw hr
  let F := canonicalFlat raw hr
  constructor
  · intro a b hab
    let x : Fin 2 → ℝ × ℝ := fun i => (((![a,b] : Fin 2 → ℂ) i).re, ((![a,b] : Fin 2 → ℂ) i).im)
    have hi : Function.Injective (![a,b] : Fin 2 → ℂ) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [hab, Ne.symm hab] at e ⊢
    have hx : Function.Injective x := by
      intro i j e
      apply hi
      exact Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
    have he : Set.range x = {(a.re,a.im),(b.re,b.im)} := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp [x]
      · intro hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact ⟨0,rfl⟩
        · exact ⟨1,(Set.mem_singleton_iff.mp hz).symm⟩
    have hw := F.globalDiagonal x hx (Fin 2)
    rw [Fintype.card_fin, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
      mul_one, he, flatPair F hr] at hw
    refine hw.trans ?_
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
    simp only [Complex.sub_re, Complex.sub_im, sq]
  · intro S _ _ p D _ V hv
    exact F.singleton S (fun i => ((p i).re,(p i).im)) D V hv
