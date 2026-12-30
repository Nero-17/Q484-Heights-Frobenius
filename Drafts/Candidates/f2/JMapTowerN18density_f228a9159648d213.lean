import Q484.JointCrystal.CurveKummerCompact
import Q484.HeightFull.FiniteKummerBase

namespace Q484.Height
open WeierstrassCurve.Affine Q484.JointCrystal
noncomputable section
variable {I K L X : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] [TopologicalSpace X]
    (W : WeierstrassCurve.Affine K) (P : I → W.Point)
local notation "El" => Point (W.baseChange L)

/-- Pull back the closed subgroup under multiplication before using density.
The support need not be injective. -/
theorem n18_dense_multiple {A : Type} [AddCommGroup A]
    (x : I → A) (support : (I → A) → X)
    (dense : DenseRange (fun n : ℤ => support (n • x)))
    (H : AddSubgroup (I → A)) (m : ℕ) (hm : 0 < m)
    (multiple : m • x ∈ H)
    (closed : ∃ Z : Set X, IsClosed Z ∧ ∀ y, support y ∈ Z ↔ m • y ∈ H)
    (div : Function.Surjective (fun y : A => m • y)) : H = ⊤ := by
  obtain ⟨Z,hZ,pre⟩ := closed
  have sub : Set.range (fun n : ℤ => support (n • x)) ⊆ Z := by
    rintro _ ⟨n,rfl⟩
    apply (pre _).mpr
    rw [smul_comm m n]
    exact H.zsmul_mem multiple n
  apply top_unique
  intro y _
  choose z hz using fun i => div (y i)
  have hy : m • z = y := funext hz
  rw [← hy]
  exact (pre z).mp (closure_minimal sub hZ (dense (support z)))

set_option maxHeartbeats 1200000 in
theorem n18_bertrand_over [CharZero K] [IsAlgClosed L]
    (F : IntermediateField K L) [FiniteDimensional K F]
    (support : (I → El) → X)
    (dense : DenseRange (fun n : ℤ => support (n • (fun i => weierstrassBasePoint W L (P i)))))
    (q : Nat.Primes → ℕ → I → El)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun y : El => m • y))
    (count : ∀ n : ℕ, n ≠ 0 → Nat.card (killedBy n El) = n^2)
    (H : AddSubgroup (I → El)) (m : ℕ) (hm : 0 < m)
    (multiple : m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (closed : ∃ Z : Set X, IsClosed Z ∧ ∀ y, support y ∈ Z ↔ m • y ∈ H)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P q hq step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    let f := adelicKummerMap W L P q hq step
    0 < f.range.index ∧
    ∀ l : Nat.Primes, Module.finrank K F * f.range.index < l.val →
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      ∀ u : I → ZMod l.val × ZMod l.val,
        ∃ g : weierstrassKernel W L l.val, g.val ∈ F.fixingSubgroup ∧
          ∀ (Q : I → El) (hQ : ∀ i, l.val • Q i = weierstrassBasePoint W L (P i)),
            weierstrassKummer W L l.val basis P Q hQ g = u := by
  intro f
  have full := n18_dense_multiple _ support dense H m hm multiple closed (div m hm)
  have pos : 0 < f.range.index := by
    apply curveKummer_discrete_index count
    letI : TopologicalSpace El := ⊥
    obtain ⟨V,hV,he⟩ := relative
    dsimp only [f]
    rw [he,full]
    simpa using hV
  let B := F.fixingSubgroup.comap (allTorsionKernel W L).subtype
  have hB : 0 < B.index ∧ B.index ≤ Module.finrank K F := by
    classical
    let r : (allTorsionKernel W L) ⧸ B → (F →ₐ[K] L) :=
      fun x => x.out.val.toAlgHom.comp F.val
    have hr : Function.Injective r := by
      intro x y e
      have he : (x.out : (allTorsionKernel W L) ⧸ B) = (y.out : (allTorsionKernel W L) ⧸ B) := by
        apply QuotientGroup.eq.mpr
        change (allTorsionKernel W L).subtype (x.out⁻¹ * y.out) ∈ F.fixingSubgroup
        rw [map_mul,map_inv]
        intro a
        have eq : x.out.val a.val = y.out.val a.val := DFunLike.congr_fun e a
        change x.out.val.symm (y.out.val a.val) = a.val
        rw [← eq,AlgEquiv.symm_apply_apply]
      simpa using he
    letI := Finite.of_injective r hr
    rw [Subgroup.index_eq_card]
    exact ⟨Nat.card_pos, (Nat.card_le_card_of_injective r hr).trans
      (by rw [Nat.card_eq_fintype_card, AlgHom.card])⟩
  let U := B.toAddSubgroup.map f
  have hd : U.index ∣ B.index * f.range.index := by
    dsimp only [U]
    rw [AddSubgroup.index_map, ← Subgroup.index_toAddSubgroup B]
    exact Nat.mul_dvd_mul (AddSubgroup.index_dvd_of_le le_sup_left) dvd_rfl
  refine ⟨pos,?_⟩
  intro l hl basis u
  letI : Fact l.val.Prime := ⟨l.property⟩
  have hp := Nat.mul_pos hB.1 pos
  obtain ⟨⟨_,g,hg,rfl⟩,hu⟩ := kummer_projection_of_bound U (adeleProjection I l basis)
    (adeleProjection_surjective l basis (div l.val l.property.pos))
    (Nat.pos_of_dvd_of_pos hd hp)
    ((Nat.le_of_dvd hp hd).trans (Nat.mul_le_mul_right _ hB.2)) hl u
  have hk : g.toMul.val ∈ weierstrassKernel W L l.val := by
    simpa only [Nat.sub_add_cancel l.property.pos] using
      (Subgroup.mem_iInf.mp g.toMul.property (l.val - 1))
  refine ⟨⟨g.toMul.val,hk⟩,hg,?_⟩
  intro Q hQ
  rw [← weierstrassKummer_independent W L l.val basis P (q l 0) (hq l) Q hQ]
  exact hu

end
end Q484.Height
