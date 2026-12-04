import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset

/-!
---
title: Decomposition of the equality indicator into swap terms
type: theorem
---
Let $q, \ell \in \mathbb{N}$ and consider strings $s, w, s', w' \in [q]^\ell$.
For a set $S \subseteq [\ell]$ of indices, let
$$K_S(s, w, s', w') = \prod_{i \in S} [\![ s_i = w'_i,\ w_i = s'_i ]\!]
  \prod_{i \notin S} \bigl([\![ s_i = s'_i,\ w_i = w'_i ]\!] - [\![ s_i = w'_i,\ w_i = s'_i ]\!]\bigr).$$
Then the indicator of the two equalities $s = s'$ and $w = w'$ decomposes as
$$[\![ s = s',\ w = w' ]\!] = \sum_{S \subseteq [\ell]} K_S(s, w, s', w').$$
The set $S$ records the indices at which $s'_i$ and $w'_i$ are swapped; the
factors at the remaining indices are correction terms.

# Formalization notes

Here $[\![ P ]\!]$ is the integer indicator `iv P`, which is $1$ if $P$
holds and $0$ otherwise. The index set $[\ell]$ is `Fin ℓ`, the alphabet
$[q]$ is `Fin q`, and a string in $[q]^\ell$ is a function `Fin ℓ → Fin q`.
-/

namespace Lax158776.SwapDecomposition

/-- The integer indicator `⟦P⟧` of a proposition: `1` if `P` holds, `0` otherwise. -/
def iv (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

variable {q ℓ : ℕ}

/-- The swap term `K_S(s, w, s', w')`: at the indices in `S` the strings `s', w'`
are compared swapped, at the remaining indices a correction factor is applied. -/
def swapTerm (S : Finset (Fin ℓ)) (s w s' w' : Fin ℓ → Fin q) : ℤ :=
  (∏ i ∈ S, iv (s i = w' i ∧ w i = s' i)) *
    ∏ i ∈ Sᶜ, (iv (s i = s' i ∧ w i = w' i) - iv (s i = w' i ∧ w i = s' i))

/-- `⟦s = s', w = w'⟧ = ∑_{S ⊆ [ℓ]} K_S(s, w, s', w')`. -/
axiom iv_eq_sum_swapTerm (s w s' w' : Fin ℓ → Fin q) :
    iv (s = s' ∧ w = w') = ∑ S : Finset (Fin ℓ), swapTerm S s w s' w'

end Lax158776.SwapDecomposition
