import Q484.CrystalFull.JetHeightMany

namespace Q484.CrystalFull
open MvPolynomial
open scoped Pointwise
variable {I F : Type} [Field F]

private def Fil27 (w : I → ℕ) (p : MvPolynomial I F) (d : ℕ) : Prop :=
  ∀ m ∈ p.support, Finsupp.weight w m ≤ d

variable {w : I → ℕ} {p q : MvPolynomial I F} {d e : ℕ}

private lemma Fil27.up (hp : Fil27 w p d) (h : d ≤ e) : Fil27 w p e :=
  fun m hm => (hp m hm).trans h

private lemma Fil27.add (hp : Fil27 w p d) (hq : Fil27 w q d) : Fil27 w (p+q) d := by
  classical
  intro m hm
  by_cases h : m ∈ p.support
  · exact hp m h
  apply hq
  rw [mem_support_iff] at hm ⊢
  simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, notMem_support_iff.mp h, zero_add] using hm

private lemma Fil27.sub (hp : Fil27 w p d) (hq : Fil27 w q d) : Fil27 w (p-q) d := by
  rw [sub_eq_add_neg]
  exact hp.add (by intro m hm; exact hq m (by simpa using hm))

private lemma Fil27.mul (hp : Fil27 w p d) (hq : Fil27 w q e) : Fil27 w (p*q) (d+e) := by
  classical
  intro m hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma fc27 (w : I → ℕ) (a : F) : Fil27 w (C a) 0 := by
  classical
  intro m hm
  by_cases h : a = 0
  · simp [h] at hm
  have he : m = 0 := by simpa [support_C,h] using hm
  simp [he]

private lemma fx27 (w : I → ℕ) (i : I) : Fil27 w (X i : MvPolynomial I F) (w i) := by
  intro m hm
  rw [support_X,Finset.mem_singleton] at hm
  simp [hm,Finsupp.weight_single]

private lemma step27 (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (h : ∀ i, Fil27 w (D (X i)) (w i + 2)) (hp : Fil27 w p d) :
    Fil27 w (D p) (d+2) := by
  classical
  let R := fun (f : MvPolynomial I F) (n : ℕ) => Fil27 w f n ∧ Fil27 w (D f) (n+2)
  have mul {f g : MvPolynomial I F} {a b : ℕ} (hf : R f a) (hg : R g b) : R (f*g) (a+b) := by
    refine ⟨hf.1.mul hg.1,?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((hf.1.mul hg.2).up (by omega)).add ((hg.1.mul hf.2).up (by omega))
  have con (a : F) : R (C a) 0 := by
    refine ⟨fc27 w a,?_⟩
    have hz : D (C a) = 0 := D.map_algebraMap a
    rw [hz]
    intro m hm
    simp at hm
  have one : R 1 0 := by simpa using con 1
  have pow (i : I) (n : ℕ) : R (X i ^ n) (n * w i) := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ,Nat.succ_mul]
      exact mul ih ⟨fx27 w i,h i⟩
  have prod (m : I →₀ ℕ) (s : Finset I) :
      R (∏ i ∈ s, X i ^ m i) (∑ i ∈ s, m i * w i) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact mul (pow i _) ih
  have hid : eval₂Hom (C : F →+* MvPolynomial I F) X = RingHom.id _ := by
    apply ringHom_ext <;> intro i <;> simp
  have eq : p = ∑ m ∈ p.support, C (p.coeff m) * ∏ i ∈ m.support, X i ^ m i := by
    conv_lhs => rw [← RingHom.id_apply p,← hid,p.as_sum,map_sum]
    exact Finset.sum_congr rfl fun m _ => eval₂Hom_monomial _ _ _ _
  rw [eq,map_sum]
  intro m hm
  obtain ⟨a,ha,hh⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hb := (mul (con (p.coeff a)) (prod a a.support)).2
  rw [zero_add] at hb
  have hw := hp a ha
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] at hw
  exact (hb m hh).trans (Nat.add_le_add_right hw 2)

private def wt27 {ι σ : Type} : JetManyCoordinates ι σ → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private lemma gen27 {ι σ : Type} [Fintype ι] [Fintype σ] [CharZero F]
    (c : ι → σ) (A B : σ → Polynomial F) (i : JetManyCoordinates ι σ) :
    Fil27 wt27 (jetManyField c A B (X i)) (wt27 i + 2) := by
  have base (s : σ) (p : MvPolynomial Bool F) :
      Fil27 (wt27 (ι := ι) (σ := σ)) (rename (jetManySlot s) (rename Sum.inr p)) 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [rename_C] using (fc27 (wt27 (ι := ι) (σ := σ)) a)
    | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
    | mul_X p j hp =>
      rw [map_mul,map_mul,rename_X,rename_X]
      cases j <;> exact hp.mul (fx27 _ _)
  have x (a : ι) (j : Fin 3) : Fil27 (wt27 (σ := σ))
      (X (Sum.inl (a,j)) : MvPolynomial (JetManyCoordinates ι σ) F) 1 := fx27 _ _
  have num (n : ℕ) : Fil27 (wt27 (ι := ι) (σ := σ))
      (n : MvPolynomial (JetManyCoordinates ι σ) F) 0 := by
    simpa using fc27 (wt27 (ι := ι) (σ := σ)) (n : F)
  have two : Fil27 (wt27 (ι := ι) (σ := σ)) (2 : MvPolynomial (JetManyCoordinates ι σ) F) 0 := by simpa using num 2
  have three : Fil27 (wt27 (ι := ι) (σ := σ)) (3 : MvPolynomial (JetManyCoordinates ι σ) F) 0 := by simpa using num 3
  have six : Fil27 (wt27 (ι := ι) (σ := σ)) (6 : MvPolynomial (JetManyCoordinates ι σ) F) 0 := by simpa using num 6
  have horiz (s : σ) (a : ι) (j : Fin 3) (α β half third inv : MvPolynomial Bool F) :
      Fil27 (wt27 (ι := ι) (σ := σ)) (rename (jetManySlot s)
        (horizontalField α β half third inv (.inl (a,j)))) 3 := by
    fin_cases j <;> simp only [horizontalField,map_mul,map_add,map_sub,map_ofNat,
      rename_X,rename_C,jetManySlot,pow_two]
    · exact (((((base _ _).mul (x a 1)).mul (x a 2)).sub
        ((two.mul (base _ _)).mul ((x a 0).mul (x a 0)))).sub
        (((two.mul (base _ _)).mul (x a 0)).up (by decide))).add
        ((base _ _).up (by decide)) |>.up (by decide)
    · exact (((base _ _).mul ((six.mul ((x a 0).mul (x a 0))).sub
        ((base _ _).up (by decide)))).mul (x a 2)).sub
        (((((three.mul (base _ _)).up (show 0 ≤ 1 by decide)).add
          ((three.mul (base _ _)).mul (x a 0))).mul (x a 1)).up (by decide))
    · exact (((((base _ _).mul (x a 0)).sub ((base _ _).up (by decide))).mul
        (x a 2)).sub ((((base _ _).mul (x a 1)).mul (fc27 _ _)).up (by decide))).up (by decide)
  rw [jetManyField,polynomialField_X]
  rcases i with ⟨a,j⟩ | (_|s)
  · change Fil27 wt27 (rename (jetManySlot (c a))
      (jetStandardField ι (A (c a)) (B (c a)) (X (.inl (a,j))))) 3
    rw [jetStandardField, polynomialField_X]
    exact horiz (c a) a j _ _ _ _ _
  · simpa [wt27] using (fc27 (wt27 (ι := ι) (σ := σ)) (1 : F)).up (show 0 ≤ 2 by decide)
  · change Fil27 wt27 (rename (jetManySlot s)
      (jetStandardField ι (A s) (B s) (X (.inr true)))) 2
    rw [jetStandardField, polynomialField_X]
    exact (base s (baseReciprocal (A s ^ 3 - 27 * B s ^ 2))).up (Nat.zero_le _)

theorem n22ManyWeightedIterate (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F]
    (c : ι → σ) (A B : σ → Polynomial F) (f : MvPolynomial (ι × Fin 3) F) (n : ℕ) :
    ∀ m ∈ ((jetManyField c A B)^[n] (rename Sum.inl f)).support,
      (∑ i ∈ m.support, m i * (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) i)) ≤ f.totalDegree + 2*n := by
  have h : Fil27 (wt27 (σ := σ)) ((jetManyField c A B)^[n] (rename Sum.inl f))
      (f.totalDegree + 2*n) := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply,mul_zero,add_zero]
      intro m hm
      simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
      refine (Finset.sum_le_sum fun i _ => show m i * wt27 i ≤ m i from ?_).trans
        ((le_totalDegree hm).trans (totalDegree_rename_le _ _))
      cases i <;> simp [wt27]
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.mul_succ,← Nat.add_assoc]
      exact step27 _ (gen27 c A B) ih
  intro m hm
  simpa only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,wt27] using h m hm
end Q484.CrystalFull
