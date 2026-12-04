import Lax158776.SwapDecomposition

/-!
---
title: Factorization of a swap term by anti-commutative indicators
type: theorem
---
For characters $g, h, x, y \in [q]$, the *anti-commutative indicator* is
$$u_{gh}(x, y) = \begin{cases} 1, & (x, y) = (g, h), \\ -1, & (x, y) = (h, g), \\ 0, & \text{otherwise}. \end{cases}$$
For every $S \subseteq [\ell]$ and all strings $s, w, s', w' \in [q]^\ell$,
the swap term $K_S$ factors into a part depending only on $s, w$ and a part
depending only on $s', w'$:
$$K_S(s, w, s', w') = \sum_{\substack{g, h \in [q]^\ell \\ \forall i \notin S:\ g_i < h_i}}
  \Bigl(\prod_{i \in S} [\![ s_i = g_i,\ w_i = h_i ]\!] \prod_{i \notin S} u_{g_i h_i}(s_i, w_i)\Bigr)
  \Bigl(\prod_{i \in S} [\![ s'_i = h_i,\ w'_i = g_i ]\!] \prod_{i \notin S} u_{g_i h_i}(s'_i, w'_i)\Bigr).$$

# Formalization notes

The swap term $K_S$ and the indicator $[\![ \cdot ]\!]$ are those of the
decomposition of the equality indicator. The anti-commutative indicator is
only used with $g < h$, where the two cases of its definition are disjoint;
the definition below is total and gives the first case precedence.
-/

namespace Lax158776.SwapFactorization

open Lax158776.SwapDecomposition

variable {q ℓ : ℕ}

/-- The anti-commutative indicator `u_{gh}(x, y)`: `1` at `(g, h)`, `-1` at `(h, g)`,
and `0` otherwise. -/
def antiComm (g h x y : Fin q) : ℤ :=
  if x = g ∧ y = h then 1 else if x = h ∧ y = g then -1 else 0

/-- Lemma 3: `K_S(s, w, s', w')` is a sum over `g, h ∈ [q]^ℓ` with `g_i < h_i` for all
`i ∉ S` of a product of a factor in `s, w` and a factor in `s', w'`. -/
axiom swapTerm_eq_sum (S : Finset (Fin ℓ)) (s w s' w' : Fin ℓ → Fin q) :
    swapTerm S s w s' w' =
      ∑ g : Fin ℓ → Fin q, ∑ h : Fin ℓ → Fin q,
        if ∀ i ∉ S, g i < h i then
          ((∏ i ∈ S, iv (s i = g i ∧ w i = h i)) *
              ∏ i ∈ Sᶜ, antiComm (g i) (h i) (s i) (w i)) *
            ((∏ i ∈ S, iv (s' i = h i ∧ w' i = g i)) *
              ∏ i ∈ Sᶜ, antiComm (g i) (h i) (s' i) (w' i))
        else 0

end Lax158776.SwapFactorization
