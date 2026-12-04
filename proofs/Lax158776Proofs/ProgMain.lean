import Lax158776Proofs.ProgFactored
import Lax158776Proofs.ProgDirect

/-!
The value and the cost of the whole program.
-/

namespace Lax158776Proofs.ProgSem

open Lax158776Proofs.Machine Lax158776Proofs.Prog Lax158776Proofs.Model Ex
open Lax158776Proofs.Asymptotics Lax489179.WordTime

namespace Main

/-- The body of the sum over `S`. -/
def bodyE : Ex := .ite (minus (times (.lit 9) popE) (.var vt)) factoredE directE

/-- The sum over `S`. -/
def sumE : Ex := .sum vS (pow2 (.var vL)) bodyE

/-- The main part divides the sum over `S` by `720`. -/
theorem mainE_eq : mainE = divE sumE (.lit 720) := rfl

/-- Words are long: `2 ^ 64 (t + 1) ≤ 2 ^ w`. -/
theorem two_pow_w {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) : 2 ^ 64 * (t + 1) ≤ 2 ^ w := by
  have h1 : t + 1 ≤ 2 ^ (16 * t) := by
    have := Nat.lt_two_pow_self (n := t)
    have : 2 ^ t ≤ 2 ^ (16 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc 2 ^ 64 * (t + 1) ≤ 2 ^ 64 * 2 ^ (16 * t) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (16 * t + 64) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hc.w_ge

/-- Updating the subset variable keeps the context. -/
theorem ctx_update {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) {S : ℕ} (hS : S < 2 ^ w) : Ctx G w t x (Function.update ρ vS S) where
  input := hc.input
  t_pos := hc.t_pos
  n_le := hc.n_le
  w_ge := hc.w_ge
  vn := by rw [Function.update_of_ne (by decide)]; exact hc.vn
  vt := by rw [Function.update_of_ne (by decide)]; exact hc.vt
  vN := by rw [Function.update_of_ne (by decide)]; exact hc.vN
  vL := by rw [Function.update_of_ne (by decide)]; exact hc.vL
  lt := by
    intro k
    by_cases hk : k = vS
    · subst hk; simpa using hS
    · rw [Function.update_of_ne hk]; exact hc.lt k

/-- `popE` computes `|S|`. -/
theorem eval_popE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) : popE.eval w x ρ = pop (2 * t) (ρ vS) := by
  have hw := two_pow_w hc
  have hsum : ∑ i ∈ Finset.range (2 * t), (bitE (.var vS) (.var vi)).eval w x
      (Function.update ρ vi i) = pop (2 * t) (ρ vS) := by
    rw [Finset.sum_congr rfl (g := fun i => if (ρ vS).testBit i then 1 else 0)]
    · rw [← Fin.sum_univ_eq_sum_range (fun i => if (ρ vS).testBit i then 1 else 0),
        pop, Model.setOf, Finset.card_filter]
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [eval_bitE]
      · simp [Ex.eval]
      · simp only [Ex.eval, Function.update_self]
        have := hc.w_ge
        omega
  simp only [popE, Ex.eval, hc.vL]
  rw [hsum]
  apply Nat.mod_eq_of_lt
  have : pop (2 * t) (ρ vS) ≤ 2 * t := by
    unfold pop; exact (Finset.card_le_univ _).trans (by simp)
  omega

/-- The branch test: it is `0` exactly when `9 |S| ≤ t`. -/
theorem eval_cond {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) :
    (minus (times (.lit 9) popE) (.var vt)).eval w x ρ = 9 * pop (2 * t) (ρ vS) - t := by
  have hw := two_pow_w hc
  have : pop (2 * t) (ρ vS) ≤ 2 * t := by
    unfold pop; exact (Finset.card_le_univ _).trans (by simp)
  simp only [minus, times, Ex.eval, Op.apply, eval_popE hc, hc.vt]
  rw [Nat.mod_eq_of_lt (a := 9) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The body computes `Z_S` as a residue. -/
theorem eval_bodyE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) (hS : ρ vS < 2 ^ (2 * t)) :
    ((bodyE.eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((ZS G t (Model.setOf (2 * t) (ρ vS)) : ℤ) : ZMod (2 ^ w)) := by
  simp only [bodyE, Ex.eval]
  split
  · rw [eval_factoredE hc, Zf_eq G t _ hS]
  · rw [eval_directE hc, Zd_eq G t _ hS]

/-- The number of 6-cliques is small: `720 · #6-cliques < 2 ^ w`. -/
theorem clique_lt {n : ℕ} (G : SimpleGraph (Fin n)) :
    720 * (G.cliqueSet 6).ncard < 2 ^ wordLength 64 n := by
  classical
  have hc : (G.cliqueSet 6).ncard ≤ n ^ 6 := by
    rw [← SimpleGraph.coe_cliqueFinset, Set.ncard_coe_finset]
    refine SimpleGraph.card_cliqueFinset_le.trans ?_
    simpa using Nat.choose_le_pow n 6
  set B := 2 ^ (Nat.log2 (n + 2) + 1) with hB
  have hnB : n + 2 < B := Nat.lt_log2_self
  have hw : 2 ^ wordLength 64 n = B ^ 64 := by
    rw [wordLength, hB, ← pow_mul, mul_comm]
  rw [hw]
  have h1 : n ^ 6 ≤ B ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 4 ^ 5 ≤ B ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h3 : B ^ 11 ≤ B ^ 64 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 0 < B ^ 6 := by positivity
  calc 720 * (G.cliqueSet 6).ncard ≤ 720 * B ^ 6 := by
        exact Nat.mul_le_mul_left _ (hc.trans h1)
    _ < B ^ 5 * B ^ 6 := by
        apply Nat.mul_lt_mul_of_pos_right _ h4
        norm_num at h2; omega
    _ = B ^ 11 := by rw [← pow_add]
    _ ≤ B ^ 64 := h3

/-- The main part computes the number of 6-cliques, given room for `720 ·` it. -/
theorem eval_mainE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) (hcl : 720 * (G.cliqueSet 6).ncard < 2 ^ w) :
    mainE.eval w x ρ = (G.cliqueSet 6).ncard := by
  have hw := two_pow_w hc
  have hwt := hc.w_ge
  have h2t : 2 ^ (2 * t) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : sumE.eval w x ρ < 2 ^ w := by
    simp only [sumE, Ex.eval]; exact Nat.mod_lt _ (by positivity)
  have hbound : (pow2 (.var vL)).eval w x ρ = 2 ^ (2 * t) := by
    rw [eval_pow2] <;> simp only [Ex.eval, hc.vL]; omega
  have hcast : ((sumE.eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((720 * (G.cliqueSet 6).ncard : ℕ) : ZMod (2 ^ w)) := by
    rw [sumE, cast_eval_sum, hbound]
    rw [Finset.sum_congr rfl (g := fun S => ((ZS G t (Model.setOf (2 * t) S) : ℤ) : ZMod (2 ^ w)))]
    · rw [← Int.cast_sum, sum_ZS G t hc.n_le]; push_cast; rfl
    · intro S hS
      rw [Finset.mem_range] at hS
      have := eval_bodyE (ctx_update hc (S := S) (by omega)) (by simpa using hS)
      simpa using this
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hcl] at hcast
  rw [mainE_eq]
  simp only [divE, Ex.eval, Op.apply]
  rw [hcast, Nat.mod_eq_of_lt (by omega)]
  omega


/-- The cost of `popE`. -/
theorem cost_popE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) : popE.cost w x ρ = 5 + 26 * t := by
  simp [popE, bitE, pow2, divE, Ex.cost, Ex.eval, hc.vL]
  ring

/-- The chosen branch costs the minimum of the two bounds. -/
theorem cost_bodyE : ∃ A d : ℕ, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ}
    {ρ : ℕ → ℕ}, Ctx G w t x ρ →
      bodyE.cost w x ρ ≤ A * (t + 1) ^ d * (2 ^ (42 * t) +
        min (2 ^ (47 * t + pop (2 * t) (ρ vS))) (2 ^ (48 * t - 8 * pop (2 * t) (ρ vS)))) := by
  obtain ⟨A₁, d₁, hf⟩ := cost_factoredE
  obtain ⟨A₂, d₂, hd⟩ := cost_directE
  refine ⟨A₁ + A₂ + 36, d₁ + d₂ + 1, ?_⟩
  intro n G w t x ρ hc
  set p := pop (2 * t) (ρ vS)
  have hcond := eval_cond hc
  simp only [minus, times] at hcond
  simp only [bodyE, Ex.cost, minus, times, cost_popE hc, hcond]
  set P := (t + 1) ^ (d₁ + d₂ + 1)
  have hX : 1 ≤ 2 ^ (42 * t) := Nat.one_le_two_pow
  have hP1 : (t + 1) ^ d₁ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have hP2 : (t + 1) ^ d₂ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have hPt : t + 1 ≤ P := by
    calc t + 1 = (t + 1) ^ 1 := (pow_one _).symm
      _ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  split_ifs with h
  · have hm : min (2 ^ (47 * t + p)) (2 ^ (48 * t - 8 * p)) = 2 ^ (47 * t + p) :=
      min_eq_left (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hm]
    have h1 := hf hc
    set Y := 2 ^ (42 * t) + 2 ^ (47 * t + p)
    have hY : 1 ≤ Y := le_trans hX (Nat.le_add_right _ _)
    have h2 : A₁ * (t + 1) ^ d₁ * Y ≤ A₁ * P * Y := by gcongr
    have h3 : 36 * (t + 1) ≤ 36 * P * Y := by nlinarith
    nlinarith
  · have hm : min (2 ^ (47 * t + p)) (2 ^ (48 * t - 8 * p)) = 2 ^ (48 * t - 8 * p) :=
      min_eq_right (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hm]
    have h1 := hd hc
    set Y := 2 ^ (42 * t) + 2 ^ (48 * t - 8 * p)
    have hY : 1 ≤ Y := le_trans hX (Nat.le_add_right _ _)
    have h2 : A₂ * (t + 1) ^ d₂ * Y ≤ A₂ * P * Y := by gcongr
    have h3 : 36 * (t + 1) ≤ 36 * P * Y := by nlinarith
    nlinarith

/-- The sum of the minima over bitmasks is `minSum`. -/
theorem sum_min_eq (t : ℕ) :
    ∑ S ∈ Finset.range (2 ^ (2 * t)),
      min (2 ^ (47 * t + pop (2 * t) S)) (2 ^ (48 * t - 8 * pop (2 * t) S)) = minSum t := by
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sum, minSum, pop]
  exact Clique.sum_setOf (2 * t)
    (fun T => ((min (2 ^ (47 * t + T.card)) (2 ^ (48 * t - 8 * T.card)) : ℕ) : ℤ))


/-- The cost of the main part, from a bound on the cost of the body. -/
theorem cost_mainE_le {A d : ℕ} (hb : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ}
    {ρ : ℕ → ℕ}, Ctx G w t x ρ →
      bodyE.cost w x ρ ≤ A * (t + 1) ^ d * (2 ^ (42 * t) +
        min (2 ^ (47 * t + pop (2 * t) (ρ vS))) (2 ^ (48 * t - 8 * pop (2 * t) (ρ vS)))))
    {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) :
    mainE.cost w x ρ ≤
      9 + 2 ^ (2 * t) * (A * (t + 1) ^ d * 2 ^ (42 * t) + 6) + A * (t + 1) ^ d * minSum t := by
  have hw := two_pow_w hc
  have hwt := hc.w_ge
  have h2t : 2 ^ (2 * t) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbound : (pow2 (.var vL)).eval w x ρ = 2 ^ (2 * t) := by
    rw [eval_pow2] <;> simp only [Ex.eval, hc.vL]; omega
  have hpc : (pow2 (.var vL)).cost w x ρ = 3 := rfl
  simp only [mainE_eq, sumE, divE, Ex.cost]
  rw [hbound, hpc]
  have hsum : ∑ S ∈ Finset.range (2 ^ (2 * t)), (bodyE.cost w x (Function.update ρ vS S) + 6) ≤
      2 ^ (2 * t) * (A * (t + 1) ^ d * 2 ^ (42 * t) + 6) + A * (t + 1) ^ d * minSum t := by
    calc _ ≤ ∑ S ∈ Finset.range (2 ^ (2 * t)), ((A * (t + 1) ^ d * 2 ^ (42 * t) + 6) +
          A * (t + 1) ^ d *
            min (2 ^ (47 * t + pop (2 * t) S)) (2 ^ (48 * t - 8 * pop (2 * t) S))) := by
          apply Finset.sum_le_sum
          intro S hS
          rw [Finset.mem_range] at hS
          have := hb (ctx_update hc (S := S) (by omega))
          rw [Function.update_self, mul_add] at this
          omega
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_min_eq, Finset.sum_const,
            Finset.card_range, smul_eq_mul]
  omega

end Main

open Classical in
theorem eval_prog {n : ℕ} (G : SimpleGraph (Fin n)) :
    prog.eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G) (fun _ => 0) =
      (G.cliqueSet 6).ncard := by
  rw [eval_prog_eq]
  exact Main.eval_mainE (ctx_body G) (Main.clique_lt G)

open Classical in
theorem cost_prog : ∃ A d : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    prog.cost (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G) (fun _ => 0) ≤
      A * (tOf n + 1) ^ d * (2 ^ (46 * tOf n) + minSum (tOf n)) + A := by
  obtain ⟨A, d, hb⟩ := Main.cost_bodyE
  refine ⟨A + 200, d, ?_⟩
  intro n G
  have hc := ctx_body G
  refine (cost_prog_le G).trans ?_
  have hm := Main.cost_mainE_le hb hc
  have hn := hc.n_le
  generalize tOf n = t at hm hn ⊢
  generalize minSum t = Y at hm ⊢
  have hP : 1 ≤ (t + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hZ8 : 256 ^ t ≤ 2 ^ (46 * t) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZ2 : 2 ^ (2 * t) ≤ 2 ^ (46 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZ44 : 2 ^ (2 * t) * 2 ^ (42 * t) ≤ 2 ^ (46 * t) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (46 * t) = Z at hZ8 hZ2 hZ44 ⊢
  generalize 2 ^ (2 * t) = F at hm hZ2 hZ44 ⊢
  generalize 2 ^ (42 * t) = X at hm hZ44 ⊢
  generalize (t + 1) ^ d = P at hm hP ⊢
  have h1 : F * (A * P * X) ≤ A * P * Z := by
    calc F * (A * P * X) = A * P * (F * X) := by ring
      _ ≤ A * P * Z := Nat.mul_le_mul_left _ hZ44
  have h2 : Z ≤ P * Z := Nat.le_mul_of_pos_left _ hP
  nlinarith
end Lax158776Proofs.ProgSem
