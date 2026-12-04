import Lax158776.SwapDecomposition
import Mathlib

namespace Lax158776Proofs.SwapDecomposition

open Lax158776.SwapDecomposition

/-- The indicator of `s = s' ∧ w = w'` is the product of the per-index indicators. -/
theorem iv_eq_prod {q ℓ : ℕ} (s w s' w' : Fin ℓ → Fin q) :
    iv (s = s' ∧ w = w') = ∏ i, iv (s i = s' i ∧ w i = w' i) := by
  unfold iv
  by_cases h : s = s' ∧ w = w'
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro i _
    rw [if_pos ⟨congrFun h.1 i, congrFun h.2 i⟩]
  · rw [if_neg h]
    have : ∃ i, ¬ (s i = s' i ∧ w i = w' i) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/--
---
conclusion: Lax158776.SwapDecomposition.iv_eq_sum_swapTerm
---
The indicator factors as a product over indices; writing each factor as
`A_i + (B_i - A_i)` with `A_i` the swapped indicator and expanding the product gives the sum over `S`.
-/
theorem iv_eq_sum_swapTerm {q ℓ : ℕ} (s w s' w' : Fin ℓ → Fin q) :
    Lax158776.SwapDecomposition.iv (s = s' ∧ w = w') =
      ∑ S : Finset (Fin ℓ), Lax158776.SwapDecomposition.swapTerm S s w s' w' := by
  rw [iv_eq_prod]
  have h : ∀ i, iv (s i = s' i ∧ w i = w' i) =
      iv (s i = w' i ∧ w i = s' i) +
        (iv (s i = s' i ∧ w i = w' i) - iv (s i = w' i ∧ w i = s' i)) := fun i => by ring
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_add, ← Finset.powerset_univ]
  rfl

end Lax158776Proofs.SwapDecomposition
