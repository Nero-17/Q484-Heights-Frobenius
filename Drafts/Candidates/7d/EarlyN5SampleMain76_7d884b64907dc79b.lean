import Q484.Smooth.KSlice
import Q484.Smooth.SliceWord
import Q484.Smooth.Kernel

namespace Q484.Smooth
set_option maxHeartbeats 4000000

theorem earlyN5SampleMain76 {K I E L : Type} [Field K] [Fintype I] [DecidableEq I]
    {s n : ℕ} (σ : K →+* ℂ) (r : Fin s → ℕ)
    (digits : Fin s × Bool → ℤ → List L) (Z : Bool → L → Matrix I I K)
    (v : Fin s × Bool → ℕ → K) (C : Fin s × Bool → Matrix I I K)
    (out : Matrix E I K) (input : Matrix I E K) :
    let u := fun (i : Fin s) t => (2 : ℤ)^(r i) * kernelFreq n t
    let A := fun b (x : Fin s × Bool) => ∑ t ∈ Finset.range (2*n+1),
      v x t • ((digits x (u x.1 t)).map (Z b)).prod
    let station := fun (z : Fin s → Bool) b (x : Fin s × Bool) =>
      (∑ t ∈ Finset.range (2*n+1), σ (v x t) •
        ((digits (x.1,z x.1) (u x.1 t)).map (fun l => (Z b l).map σ)).prod) + (C x).map σ
    ∀ z b i j, σ (sliceK (A b + C) word out input (z,i,j)) =
      sliceK (station z b) word (out.map σ) (input.map σ) (z,i,j) := by
  intro u A station z b i j
  have prodMap (l : List L) :
      ((l.map (Z b)).prod).map σ = (l.map (fun a => (Z b a).map σ)).prod := by
    induction l with
    | nil =>
      ext a c : 1
      by_cases h : a = c <;> simp [Matrix.one_apply, h]
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← ih]
      ext p q : 1
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have same (a : Fin s) : (A b (a,z a)).map σ + (C (a,z a)).map σ =
      station z b (a,z a) := by
    unfold station A
    congr 1
    ext p q : 1
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun w => σ (v (a,z a) t) * w)
      (congrArg (fun T : Matrix I I ℂ => T p q) (prodMap (digits (a,z a) (u a t))))
  rw [sliceK_map_add]
  have hw : (word z).map (fun x => (A b x).map σ + (C x).map σ) =
      (word z).map (station z b) := by
    simp only [word, List.map_map, Function.comp_def]
    exact congrArg (fun g => (List.finRange s).map g) (funext same)
  change ((out.map σ) * ((word z).map (fun x => (A b x).map σ + (C x).map σ)).prod *
    (input.map σ)) i j = _
  rw [hw]
  rfl

end Q484.Smooth
