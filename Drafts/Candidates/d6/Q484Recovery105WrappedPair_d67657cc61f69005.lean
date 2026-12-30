import Q484.Compression.AssembleBox
import Q484.Compression.FullStationDefs

namespace Q484.Compression.BoxInputs
open Q484.Compression
open scoped Classical Kronecker
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery105WrappedPair {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {F : Type} {s : ℕ} (f : (Fin k → Fin N) ↪ F)
    (A : Matrix (W × (Fin k → Fin N)) F ℂ) (D₁ : Matrix F (W × (Fin k → Fin N)) ℂ)
    (x : ℝ) (t : Bool → Fin (k*s) × Bool) (w : Bool → ℕ → ℂ) (shift : Bool → ℕ → ℤ) :
    letI := u.finΛ
    letI := u.decΛ
    let Z := Q484.Compression.RetainedBox full m J × (↥full → u.Λ)
    let e := (Equiv.prodAssoc Z W (Fin k → Fin N)).trans
      (Equiv.prodCongr (Fintype.equivFin Z) (Equiv.refl (W × (Fin k → Fin N))))
    let station := fun b => Q484.Compression.fullWaveStation f A D₁ x (t b) (w b) (shift b)
    let lifted := fun b => Q484.Compression.distinguishedLift e (station b)
    ∀ active : Finset (Fin k) → (Fin k → Fin N) → Matrix (Z × W) (Z × W) ℂ,
      let passive := fun b => Q484.Compression.boxAlphabet N active (Sum.inl (station b))
      (∀ b, lifted b = passive b) ∧
      (u.C * lifted false * u.R) * (u.C * lifted true * u.R) =
        u.C * (passive false * passive true) * u.R ∧
      u.R * ((u.C * lifted false * u.R) * (u.C * lifted true * u.R)) * u.C =
        passive false * passive true := by
  letI := u.finΛ
  letI := u.decΛ
  intro Z e station lifted active passive
  have same (b : Bool) : lifted b = passive b := by
    ext i j
    change (1 : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card Z)) ℂ)
        (Fintype.equivFin Z i.1.1) (Fintype.equivFin Z j.1.1) *
        station b (i.1.2, i.2) (j.1.2, j.2) =
      if i.1.1 = j.1.1 then station b (i.1.2, i.2) (j.1.2, j.2) else 0
    rw [Matrix.one_apply, (Fintype.equivFin Z).injective.eq_iff]
    split <;> simp
  have both : (u.C * lifted false * u.R) * (u.C * lifted true * u.R) =
      u.C * (passive false * passive true) * u.R := by
    rw [same false, same true, Matrix.mul_assoc (u.C * passive false) u.R,
      ← Matrix.mul_assoc u.R, ← Matrix.mul_assoc u.R, u.hrc, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨same, both, ?_⟩
  rw [both, ← Matrix.mul_assoc u.R, ← Matrix.mul_assoc u.R, u.hrc,
    Matrix.one_mul, Matrix.mul_assoc, u.hrc, Matrix.mul_one]

end Q484.Compression.BoxInputs
