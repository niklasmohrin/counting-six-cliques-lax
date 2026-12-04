import Lax158776Proofs.Machine.Program

/-!
Specifications of structured code with cost bounds, and the loop rule.

`Spec w c P Q T`: from every state satisfying `P`, the code `c` runs to a state
satisfying `Q` executing at most `T` instructions.
-/

namespace Lax158776Proofs.Machine

open Lax808846.Ram

/-- Total correctness with a bound on the number of executed instructions. -/
def Spec (w : ℕ) (c : Code) (P Q : State → Prop) (T : ℕ) : Prop :=
  ∀ s, P s → ∃ s' k, Exec w c s s' k ∧ k ≤ T ∧ Q s'

namespace Spec

variable {w : ℕ} {c : Code}

/-- The loop rule with a countdown: `I j` holds when `j` iterations remain, the
iteration that leaves `j` remaining costs at most `T j`. -/
theorem loop {a : ℕ} (I : ℕ → State → Prop) (Tb : ℕ → ℕ)
    (hz : ∀ s, I 0 s → s.mem (a % 2 ^ w) = 0)
    (hnz : ∀ j s, I (j + 1) s → s.mem (a % 2 ^ w) ≠ 0)
    (hb : ∀ j, Spec w c (I (j + 1)) (I j) (Tb j)) (m : ℕ) :
    Spec w (.loop a c) (I m) (I 0) (∑ j ∈ Finset.range m, (Tb j + 2) + 1) := by
  induction m with
  | zero => intro s hs; exact ⟨s, 1, .loop_exit (hz s hs), by simp, hs⟩
  | succ m ih =>
    intro s hs
    obtain ⟨s₁, k₁, he₁, hk₁, h₁⟩ := hb m s hs
    obtain ⟨s₂, k₂, he₂, hk₂, h₂⟩ := ih s₁ h₁
    refine ⟨s₂, k₁ + 2 + k₂, .loop_iter (hnz m s hs) he₁ he₂, ?_, h₂⟩
    rw [Finset.sum_range_succ]; omega

end Spec

end Lax158776Proofs.Machine
