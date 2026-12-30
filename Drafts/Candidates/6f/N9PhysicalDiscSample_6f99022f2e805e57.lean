import U8DiscJetOuterCoefficientIdentity
import Q484.Local.DiscReceivingRows
import Q484.Smooth.GlobalShiftLetter
import Q484.Readout.ShiftConjugate
import Q484.Local.GridTaylor
namespace Q484.Local
open scoped Classical Fin.CommRing
open Q484.Arch Q484.Smooth Q484.Readout Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 5000000
theorem n9PhysicalDiscSample : open Q484.Arch Q484.Local Q484.Smooth Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical Fin.CommRing in
∀ {F V : Type} [Field F] {n N l : ℕ} [NeZero N]
    (K : V → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (J : ℕ) (C₁ precision : ℝ)
    (mark : V → Fin n → ZMod N) (z : ∀ v, Fin n → K v) (hz : ∀ v i, ‖z v i‖ ≤ 1)
    (removed : FullGrid (Fin n) N → Prop)
    (P : FullGrid (Fin n) N → (Fin l → ℕ) → F),
    let A := ⌈C₁ * precision⌉₊
    let jets := jetIndices l J
    let idx := globalJetOrder (FullGrid (Fin n) N) l J
    let π := fun v => shiftPerm jets idx (discShear (mark v))
    let keep := (discIndices n A).image (Finsupp.equivFunOnFinite.symm : (Fin n → ℕ) → (Fin n →₀ ℕ))
    let b := fun (r : FullGrid (Fin n) N) (j : Fin l → ℕ) (u : Fin n →₀ ℕ) =>
      if removed r then 0 else zeroSpecialize
        (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, u i),
          MvPolynomial.C (P r k) * (∏ i, discSubstitution h ((r.1.val : F) / N) i ^ k i).coeff
            (discIndex j (fun i => u i)))
    let jet := fun (r : FullGrid (Fin n) N) j => if removed r then 0 else
      zeroSpecialize (discJet h ((r.1.val : F) / N) A J (P r) j)
    let raw := shiftedJet jets idx 1 jet
    let sample := fun v => (waveShear (π v) raw).map (MvPolynomial.map (algebraMap F (K v)))
    let row := fun t : Fin n →₀ ℕ => raw.map (fun p => p.coeff t)
    let weight := fun v (t : Fin n →₀ ℕ) => ∏ i ∈ t.support, z v i ^ t i
    (∀ v i, π v i = (i.1, discShear (mark v) i.2) ∧
      (π v).symm i = (i.1, (discShear (mark v)).symm i.2)) ∧
    (∀ v, sample v = (waveShear (π v) ((polyGridJet jets
      (fun r j => ∑ u ∈ keep, b r j u * monomial u (1 : F))).submatrix idx idx)).map
        (MvPolynomial.map (algebraMap F (K v)))) ∧
    ∃ support : Finset (Fin n →₀ ℕ), (∀ v t, ‖weight v t‖ ≤ 1) ∧
      ∀ v, (sample v).map (eval (z v)) =
        ∑ t ∈ support, weight v t • (waveShear (π v) (row t)).map (algebraMap F (K v)) := by
  classical
  intro F V field n N l nz K norms alg h J C₁ precision mark z hz removed P A jets idx π keep b jet raw sample row weight
  refine ⟨fun v i => ⟨rfl, rfl⟩, ?_, ?_⟩
  · have hjet (r : FullGrid (Fin n) N) (i k : ↥jets) :
        jet r (i.val - k.val) = ∑ u ∈ keep, b r (i.val - k.val) u * monomial u (1 : F) := by
      have hi := (mem_jetIndices l J i.val).mp i.property
      have hd : (∑ t, (i.val - k.val) t) ≤ J :=
        (Finset.sum_le_sum (s := Finset.univ) (fun t _ => Nat.sub_le (i.val t) (k.val t))).trans hi.le
      by_cases hr : removed r
      · simp [jet, b, hr]
      · simp only [jet, b, if_neg hr]
        exact (u8DiscJetOuterCoefficientIdentity h ((r.1.val : F) / N) (P r) A J (i.val - k.val) hd).2
    have he : raw = (polyGridJet jets
        (fun r j => ∑ u ∈ keep, b r j u * monomial u (1 : F))).submatrix idx idx := by
      ext i k : 1
      simp only [raw, shiftedJet, Matrix.of_apply, Equiv.Perm.one_apply, polyGridJet,
        Matrix.submatrix_apply]
      rw [hjet _ (idx i).2 (idx k).2]
      split_ifs <;> simp_all only [and_self, and_true, true_and, not_true_eq_false, and_false, false_and]
    intro v
    unfold sample
    rw [he]
  · let support := Finset.univ.biUnion fun i : JetIndex l J × FullGrid (Fin n) N =>
      Finset.univ.biUnion fun j : JetIndex l J × FullGrid (Fin n) N => (raw i j).support
    refine ⟨support, ?_, ?_⟩
    · intro v t
      dsimp only [weight]
      rw [norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz v i)
    · intro v
      ext i j
      simp only [sample, Matrix.map_apply, waveShear, Matrix.submatrix_apply,
        MvPolynomial.eval_map, MvPolynomial.eval₂_eq, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, row, weight]
      have sub : (raw (π v i) (π v j)).support ⊆ support := by
        intro u hu
        exact Finset.mem_biUnion.mpr ⟨π v i, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨π v j, Finset.mem_univ _, hu⟩⟩
      rw [Finset.sum_subset sub (by
        intro u _ hu
        rw [MvPolynomial.notMem_support_iff.mp hu, map_zero, zero_mul])]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end Q484.Local
