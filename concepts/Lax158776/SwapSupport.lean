import Lax158776.SwapDecomposition

/-!
---
title: Support of a swap term
type: theorem
---
Fix $S \subseteq [\ell]$. For strings $s, w' \in [q]^\ell$, let
$$\mathcal S_{s,w'} = \{ (w, s') \in [q]^\ell \times [q]^\ell \mid K_S(s, w, s', w') \neq 0 \}.$$
Then
$$\bigl|\{ (s, w') \mid \mathcal S_{s,w'} \neq \emptyset \}\bigr| \le q^{2\ell - |S|}
\qquad\text{and}\qquad
\sum_{s, w' \in [q]^\ell} |\mathcal S_{s,w'}| \le q^{2\ell}\, 2^{\ell - |S|}.$$

# Formalization notes

The swap term $K_S$ is that of the decomposition of the equality indicator.
This concept states the two counting bounds of the lemma. Its further claim,
that $\mathcal S_{s,w'}$ can be enumerated in $O(\ell(1 + |\mathcal S_{s,w'}|))$
time and $O(\ell)$ space, is a property of an algorithm; it is realized and
accounted for inside the program of the main theorem rather than stated
separately.
-/

namespace Lax158776.SwapSupport

open Lax158776.SwapDecomposition

variable {q ℓ : ℕ}

/-- The support `𝒮_{s,w'}`: the pairs `(w, s')` for which `K_S(s, w, s', w')` is nonzero. -/
def support (S : Finset (Fin ℓ)) (s w' : Fin ℓ → Fin q) :
    Finset ((Fin ℓ → Fin q) × (Fin ℓ → Fin q)) :=
  {p | swapTerm S s p.1 p.2 w' ≠ 0}

/-- Lemma 4, first bound: at most `q ^ (2ℓ - |S|)` pairs `(s, w')` have a nonempty support. -/
axiom card_support_nonempty_le (S : Finset (Fin ℓ)) :
    (Finset.univ.filter fun p : (Fin ℓ → Fin q) × (Fin ℓ → Fin q) =>
        (support S p.1 p.2).Nonempty).card ≤ q ^ (2 * ℓ - S.card)

/-- Lemma 4, second bound: the supports have total size at most `q ^ (2ℓ) * 2 ^ (ℓ - |S|)`. -/
axiom sum_card_support_le (S : Finset (Fin ℓ)) :
    ∑ s : Fin ℓ → Fin q, ∑ w' : Fin ℓ → Fin q, (support S s w').card ≤
      q ^ (2 * ℓ) * 2 ^ (ℓ - S.card)

end Lax158776.SwapSupport
