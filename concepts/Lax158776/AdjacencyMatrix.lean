import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
---
title: Adjacency-matrix encoding of a graph
type: definition
---
A graph $G$ on the vertices $\{0, \dots, n-1\}$ is handed to a word RAM as the
list of numbers consisting of $n$ followed by the $n^2$ entries of its
adjacency matrix in row-major order: the entry at position $1 + n u + v$ is
$1$ if $u v \in E(G)$ and $0$ otherwise.

# Formalization notes

Through the indexed read-only input of the word RAM, a program can test any
vertex pair for adjacency with a constant number of instructions; this is the
read-only random access to the adjacency matrix assumed in the paper. The
vertex count is given explicitly so that a program need not recover it from
the input length. The diagonal entries are $0$, since simple graphs have no
loops. The adjacency relation is required to be decidable
(`[DecidableRel G.Adj]`) so that the encoding can be computed; the encoding
does not depend on the chosen decision procedure.
-/

namespace Lax158776.AdjacencyMatrix

/-- The input `n, A₀₀, A₀₁, …, A_{n-1,n-1}`, where `A_{uv}` is `1` if `u` and `v`
are adjacent in `G` and `0` otherwise. -/
def encode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  n :: (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => if G.Adj u v then 1 else 0

end Lax158776.AdjacencyMatrix
