import Lax808846.Ram

/-!
---
title: Bounded working memory of a word RAM
type: definition
---
A word RAM program, started on input $x$ at word length $w$, *uses at most
$K$ memory cells* if throughout its run every memory cell with address $K$
or larger contains $0$. All information the program keeps is then stored in
the cells $0, \dots, K-1$, that is, in $K w$ bits.

# Formalization notes

The machine is the word RAM of lax-808846: its input is a separate read-only
array and its output an append-only tape, neither of which is charged, as is
customary for sublinear space bounds. The bound is checked at every state
the machine reaches. Writing $0$ to a high cell and reading a high cell are
harmless and permitted, since neither lets the program store information
there.

With a constant $K$ and words of $\Theta(\log n)$ bits, the program uses
$O(\log n)$ bits of working memory.
-/

namespace Lax158776.MemoryBound

open Lax808846.Ram

/-- Started on input `x` at word length `w`, the program `p` never holds a nonzero
value in a memory cell with address `K` or larger. -/
def UsesAtMostCells (w : ℕ) (p : Program) (x : List ℕ) (K : ℕ) : Prop :=
  ∀ (k : ℕ) (s : State), run w p k (initState x) = some s → ∀ a ≥ K, s.mem a = 0

end Lax158776.MemoryBound
