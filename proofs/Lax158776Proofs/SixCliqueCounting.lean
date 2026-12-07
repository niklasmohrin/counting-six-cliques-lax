import Lax158776.SixCliqueCounting
import Lax158776Proofs.ProgMain

namespace Lax158776Proofs.SixCliqueCounting

open Lax808846.Ram Lax489179.WordTime Lax158776.AdjacencyMatrix Lax158776.MemoryBound
open Lax158776Proofs.Machine Lax158776Proofs.Prog Lax158776Proofs.ProgSem Lax158776Proofs.Asymptotics

theorem height_prog : prog.height = 73 := by decide +kernel

/--
---
conclusion: Lax158776.SixCliqueCounting.sixCliqueCounting
---
The program evaluates `Z = ∑_{S ⊆ [ℓ]} Z_S = 6! · #(6-cliques)`, each `Z_S` by the
factored evaluation (Lemma 5, via Lemma 3) when `9|S| ≤ t` and by the direct evaluation
(Lemma 6, via Lemma 4) otherwise, with `q = 256` and words of `64 (⌊\log₂(n+2)⌋ + 1)` bits.
It is written in a small expression language whose compiler to the word RAM is verified:
compiled code computes the value of the expression, runs within an explicit cost, and
uses a number of cells bounded by the nesting height of the expression. The cost is
`O(t^d (2^{44 t} + n^6 ∑_S \min(2^{|S|-t}, q^{-|S|})))` for `n = 256^t`.
The first term `2^{44 t}` is the paper's `n^{11/2}`; altogether the cost is
`O(n^{6 - 1/32} \text{ polylog } n) ⊆ O(n^{5.97})`.
-/
theorem sixCliqueCounting :
    ∃ (p : Program) (b K : ℕ) (C : ℝ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ t : ℕ, (t : ℝ) ≤ C * ((n : ℝ) + 2) ^ (5.97 : ℝ) ∧
          RunsTo (wordLength b n) p (encode G) [(G.cliqueSet 6).ncard] t ∧
          UsesAtMostCells (wordLength b n) p (encode G) K := by
  obtain ⟨A, d, hcost⟩ := cost_prog
  obtain ⟨C, hC⟩ := cost_isBigO (A + 2) d
  refine ⟨program prog.code, 64, 1 + prog.height, C, fun n G _ => ?_⟩
  -- All decision procedures for adjacency agree; reduce to the classical one.
  obtain rfl : ‹DecidableRel G.Adj› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  classical
  have hw : 2 + prog.height ≤ 2 ^ wordLength 64 n := by
    rw [height_prog]
    have : 64 ≤ wordLength 64 n := by
      unfold wordLength; nlinarith [Nat.zero_le (Nat.log2 (n + 2))]
    calc 2 + 73 ≤ 2 ^ 64 := by norm_num
      _ ≤ 2 ^ wordLength 64 n := Nat.pow_le_pow_right (by norm_num) this
  obtain ⟨⟨t, ht, hrun⟩, hmem⟩ := Ex.program_spec prog hw (encode G)
  rw [eval_prog] at hrun
  refine ⟨t, ?_, hrun, hmem⟩
  have h1 := hcost G
  have h2 := hC n
  have : t ≤ (A + 2) * (tOf n + 1) ^ d * (2 ^ (44 * tOf n) + minSum (tOf n)) + (A + 2) := by
    have : A * (tOf n + 1) ^ d * (2 ^ (44 * tOf n) + minSum (tOf n)) ≤
        (A + 2) * (tOf n + 1) ^ d * (2 ^ (44 * tOf n) + minSum (tOf n)) := by
      gcongr; omega
    omega
  calc (t : ℝ) ≤ (((A + 2) * (tOf n + 1) ^ d * (2 ^ (44 * tOf n) + minSum (tOf n)) + (A + 2) : ℕ) : ℝ) := by
        exact_mod_cast this
    _ ≤ C * ((n : ℝ) + 2) ^ (5.97 : ℝ) := h2

end Lax158776Proofs.SixCliqueCounting
