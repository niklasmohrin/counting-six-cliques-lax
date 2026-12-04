import Lax158776.AdjacencyMatrix
import Lax158776.MemoryBound
import Lax489179.WordTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
---
title: Counting 6-Cliques in O(n^5.97) Time and O(log n) Space
type: theorem
---
The number of $6$-cliques in an $n$-vertex graph can be computed in
$O(n^{5.97})$ time and $O(\log n)$ space, given read-only random access to
its adjacency matrix.

Precisely, there are a word RAM program $p$ and constants $b$, $K$, $C$
such that for every $n$ and every graph $G$ on the vertices
$\{0, \dots, n-1\}$, the program, run on the adjacency matrix of $G$ with
words of $b(\lfloor \log_2 (n+2) \rfloor + 1)$ bits,
- halts after at most $C (n+2)^{5.97}$ instructions,
- having written exactly the number of $6$-cliques of $G$ to its output, and
- never holds a nonzero value in a memory cell with address $K$ or larger.

# Formalization notes

A $6$-clique is a set of six pairwise adjacent vertices (`G.cliqueSet 6`).

The machine is the word RAM of lax-808846, which charges one step per
instruction and gives constant-time indexed access to its read-only input;
the input is the adjacency-matrix encoding. The word length is the
logarithmic word length of lax-489179. The program and the constants are
chosen before the graph, so a single uniform algorithm is asserted.

Working memory is $K$ words of $b(\lfloor \log_2 (n+2) \rfloor + 1)$ bits,
hence $O(\log n)$ bits. The word length is fixed to exactly this value
rather than bounded from below, since longer words would make $K$ words
more than $O(\log n)$ bits. The additive $2$ in the time bound makes the
bound meaningful for very small $n$.
-/

namespace Lax158776.SixCliqueCounting

open Lax808846.Ram Lax489179.WordTime Lax158776.AdjacencyMatrix Lax158776.MemoryBound

/-- Theorem 1: one word RAM program counts the `6`-cliques of every `n`-vertex graph from
its adjacency matrix within `C (n + 2) ^ 5.97` steps, using `K` words of `O(log n)` bits. -/
axiom sixCliqueCounting :
    ∃ (p : Program) (b K : ℕ) (C : ℝ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ t : ℕ, (t : ℝ) ≤ C * ((n : ℝ) + 2) ^ (5.97 : ℝ) ∧
          RunsTo (wordLength b n) p (encode G) [(G.cliqueSet 6).ncard] t ∧
          UsesAtMostCells (wordLength b n) p (encode G) K

end Lax158776.SixCliqueCounting
