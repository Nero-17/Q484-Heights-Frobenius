import Q484.Tensor.LocalPath

namespace Q484.Tensor

theorem ft15OrderedLocalPair {ι S I K : Type} [NormedField K]
    (w : List S) (A : S → Matrix I I K)
    (Q : S → Matrix I I (MvPolynomial ι K)) (x : ι → K)
    (B P loss : ℝ)
    (hA : ∀ s ∈ w, ∀ i j, ‖A s i j‖ ≤ B)
    (hQ : ∀ s ∈ w, ∀ i j, ‖MvPolynomial.eval x (Q s i j)‖ ≤ B)
    (herror : ∀ s ∈ w, ∀ i j,
      ‖A s i j - MvPolynomial.eval x (Q s i j)‖ ≤ (2 : ℝ) ^ (-30 * P + loss)) :
    List.Forall₂ (fun R L => ∀ i j, localPair B ((2 : ℝ) ^ (-30 * P + loss))
      (R i j) (MvPolynomial.eval x (L i j))) (w.map A) (w.map Q) := by
  induction w with
  | nil => exact List.Forall₂.nil
  | cons s w ih =>
    refine List.Forall₂.cons ?_ (ih ?_ ?_ ?_)
    · intro i j
      exact ⟨hA s List.mem_cons_self i j, hQ s List.mem_cons_self i j,
        herror s List.mem_cons_self i j⟩
    · exact fun a ha => hA a (List.mem_cons_of_mem s ha)
    · exact fun a ha => hQ a (List.mem_cons_of_mem s ha)
    · exact fun a ha => herror a (List.mem_cons_of_mem s ha)

end Q484.Tensor
