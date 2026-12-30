import Q484.Smooth.GlobalPassive
import Q484.Compression.BoxAlphabet
namespace Q484.Smooth
open Q484.Compression
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

theorem earlyN5PassiveMask121
    {A L Q Λ F W T V : Type} {k N : ℕ}
    [DecidableEq A] [DecidableEq L] [DecidableEq Q] [DecidableEq W]
    (lab : Λ ≃ L × Q)
    (fr₀ : W × (Fin k → Fin N) ≃ F) (fr : T → W × (Fin k → Fin N) ≃ F)
    (G : V → Matrix (A × L) (A × L) ℂ)
    (x : T → Finset (Fin k) → (Fin k → Fin N) → Q × W → V) :
    ∀ t (mask : Finset (Fin k)),
    let π := (globalPassiveCol lab fr₀ A).trans (globalPassiveCol lab (fr t) A).symm
    let ρ := fr₀.trans (fr t).symm
    (boxAlphabet N (fun s i => spectatorAction (Q × W) G (x t s i)) (.inr mask)).submatrix π π =
      boxAlphabet N (fun s i => spectatorAction (Q × W) G
        (fun w => x t s (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1))) (.inr mask) := by
  intro t mask π ρ
  let e := Equiv.prodAssoc (A × L) (Q × W) (Fin k → Fin N)
  let r := fun p : (Q × W) × (Fin k → Fin N) =>
    ((p.1.1,(ρ (p.1.2,p.2)).1),(ρ (p.1.2,p.2)).2)
  have inj : Function.Injective r := by
    rintro ⟨⟨q,w⟩,i⟩ ⟨⟨q',w'⟩,i'⟩ h
    simp only [r, Prod.mk.injEq] at h
    have hρ : (w,i) = (w',i') := ρ.injective (Prod.ext h.1.2 h.2)
    have hw : w = w' := congrArg Prod.fst hρ
    have hi : i = i' := congrArg Prod.snd hρ
    exact Prod.ext (Prod.ext h.1.1 hw) hi
  have step (a : A × L) (p : (Q × W) × (Fin k → Fin N)) :
      π (e.symm (a,p)) = e.symm (a,r p) := by
    rcases a with ⟨a,l⟩
    rcases p with ⟨⟨q,w⟩,i⟩
    simp [π,e,r,ρ,globalPassiveCol]
  have entry (B : (Fin k → Fin N) → Q × W → V)
      (a b : A × L) (p q : (Q × W) × (Fin k → Fin N)) :
      Matrix.blockDiagonal (fun i => spectatorAction (Q × W) G (B i))
        (e.symm (a,p)) (e.symm (b,q)) =
        Matrix.blockDiagonal (fun j : (Q × W) × (Fin k → Fin N) => G (B j.2 j.1))
          (a,p) (b,q) :=
    congrArg (fun M : Matrix ((A × L) × ((Q × W) × (Fin k → Fin N))) ((A × L) × ((Q × W) × (Fin k → Fin N))) ℂ => M (a,p) (b,q))
      (spectator_blocks (fun i w => G (B i w)))
  ext ⟨⟨a,w⟩,i⟩ ⟨⟨b,v⟩,j⟩ : 1
  change Matrix.blockDiagonal (fun i => spectatorAction (Q × W) G (x t mask i))
    (π (e.symm (a,w,i))) (π (e.symm (b,v,j))) =
    Matrix.blockDiagonal (fun i => spectatorAction (Q × W) G
      (fun w => x t mask (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1)))
      (e.symm (a,w,i)) (e.symm (b,v,j))
  rw [step, step, entry, entry]
  simp only [Matrix.blockDiagonal_apply, inj.eq_iff]
  <;> rfl
end Q484.Smooth
