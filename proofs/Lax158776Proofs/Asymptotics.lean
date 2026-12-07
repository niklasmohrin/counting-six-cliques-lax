import Mathlib

/-!
Asymptotic bookkeeping for the running time of the 6-clique program.

The program works with the parameters `q = 256`, `t = tOf n`, `N = 256 ^ t`
(so that `n ≤ N`), and strings of length `ℓ = 2 t`. Its exact step count is
bounded by `A * (t + 1) ^ d * (2 ^ (44 t) + minSum t) + A` for constants
`A, d`, where `minSum t = ∑_{S ⊆ [2t]} min (2 ^ (47 t + |S|)) (2 ^ (48 t - 8 |S|))`
is `N ^ 6 ∑_S min (2 ^ (|S| - t), q ^ (-|S|))`. This file shows that such a
bound is `O((n + 2) ^ 5.97)`.
-/

namespace Lax158776Proofs.Asymptotics

/-- The number of base-256 digits used for a vertex: the least `t ≥ 1` with
`n ≤ 256 ^ t`. -/
def tOf (n : ℕ) : ℕ := max 1 (Nat.clog 256 n)

/-- `N ^ 6 ∑_{S ⊆ [2t]} min (2 ^ (|S| - t), 256 ^ (-|S|))` for `N = 256 ^ t`,
written with natural-number exponents. -/
def minSum (t : ℕ) : ℕ :=
  ∑ S : Finset (Fin (2 * t)), min (2 ^ (47 * t + S.card)) (2 ^ (48 * t - 8 * S.card))

open Filter Topology

/-- A polynomial times a geometric sequence with ratio in `(0, 1)` is bounded. -/
theorem poly_geom_bdd (d : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ K : ℝ, ∀ t : ℕ, ((t : ℝ) + 1) ^ d * q ^ t ≤ K := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (r := q)
    (by rw [abs_of_pos hq0]; exact hq1)
  rw [← Nat.cofinite_eq_atTop] at h
  obtain ⟨K, hK⟩ := h.bddAbove_range_of_cofinite
  refine ⟨K / q, fun t => ?_⟩
  have := hK ⟨t + 1, rfl⟩
  rw [le_div_iff₀ hq0]
  push_cast at this
  calc ((t : ℝ) + 1) ^ d * q ^ t * q = ((t : ℝ) + 1) ^ d * q ^ (t + 1) := by ring
    _ ≤ K := this

/-- The square-root bound on `minSum`. -/
theorem minSum_le (t : ℕ) :
    (minSum t : ℝ) ≤ (Real.sqrt 2 ^ 95 * (1 + (Real.sqrt 2 ^ 7)⁻¹) ^ 2) ^ t := by
  set c := Real.sqrt 2 with hc
  have hc2 : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcpos : 0 < c := by positivity
  have hc1 : 1 ≤ c := by nlinarith
  set y := (c ^ 7)⁻¹ with hy
  have two_pow : ∀ k : ℕ, (2 : ℝ) ^ k = c ^ (2 * k) := fun k => by rw [pow_mul, hc2]
  have hterm : ∀ S : Finset (Fin (2 * t)),
      ((min (2 ^ (47 * t + S.card)) (2 ^ (48 * t - 8 * S.card)) : ℕ) : ℝ) ≤
        c ^ (95 * t) * y ^ S.card := by
    intro S
    have hS : S.card ≤ 2 * t := by simpa using S.card_le_univ
    have key : ((min (2 ^ (47 * t + S.card)) (2 ^ (48 * t - 8 * S.card)) : ℕ) : ℝ) ≤
        c ^ (95 * t - 7 * S.card) := by
      push_cast
      rcases le_total (47 * t + S.card) (48 * t - 8 * S.card) with h | h
      · refine (min_le_left _ _).trans ?_
        rw [two_pow]; exact pow_le_pow_right₀ hc1 (by omega)
      · refine (min_le_right _ _).trans ?_
        rw [two_pow]; exact pow_le_pow_right₀ hc1 (by omega)
    refine key.trans (le_of_eq ?_)
    have : c ^ (95 * t) = c ^ (95 * t - 7 * S.card) * (c ^ 7) ^ S.card := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [this, mul_assoc, ← mul_pow, hy, mul_inv_cancel₀ (by positivity), one_pow, mul_one]
  calc (minSum t : ℝ) = ∑ S : Finset (Fin (2 * t)),
        ((min (2 ^ (47 * t + S.card)) (2 ^ (48 * t - 8 * S.card)) : ℕ) : ℝ) := by
        simp only [minSum, Nat.cast_sum]
    _ ≤ ∑ S : Finset (Fin (2 * t)), c ^ (95 * t) * y ^ S.card :=
        Finset.sum_le_sum fun S _ => hterm S
    _ = c ^ (95 * t) * (1 + y) ^ (2 * t) := by
        rw [← Finset.mul_sum]; congr 1
        rw [add_comm, ← Fin.sum_pow_mul_eq_add_pow]
        simp
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 95 t, mul_comm 2 t]

/-- `256 ^ 5.97` is large: its fourth power is at least `2 ^ 191`. -/
theorem B_pow_four : (2 : ℝ) ^ 191 ≤ ((256 : ℝ) ^ (5.97 : ℝ)) ^ 4 := by
  rw [← Real.rpow_mul_natCast (by norm_num)]
  have h1 : (256 : ℝ) ^ ((191 / 8 : ℝ)) ≤ (256 : ℝ) ^ ((5.97 : ℝ) * ((4 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine le_trans (le_of_eq ?_) h1
  have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
  rw [this, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The ratio bound for `minSum`. -/
theorem M_lt_B :
    Real.sqrt 2 ^ 95 * (1 + (Real.sqrt 2 ^ 7)⁻¹) ^ 2 < (256 : ℝ) ^ (5.97 : ℝ) := by
  set c := Real.sqrt 2 with hc
  have hc2 : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcpos : 0 < c := by positivity
  have hc14 : 1.4 ≤ c := by nlinarith
  have h7 : c ^ 7 = 8 * c := by
    have : c ^ 7 = (c ^ 2) ^ 3 * c := by ring
    rw [this, hc2]; norm_num
  have hy : (c ^ 7)⁻¹ ≤ 1 / 11.2 := by
    rw [h7, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hy0 : 0 ≤ (c ^ 7)⁻¹ := by positivity
  have h8 : (1 + (c ^ 7)⁻¹) ^ 8 < 2 := by
    calc (1 + (c ^ 7)⁻¹) ^ 8 ≤ (1 + 1 / 11.2) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      _ < 2 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  refine lt_of_lt_of_le ?_ B_pow_four
  have : (c ^ 95 * (1 + (c ^ 7)⁻¹) ^ 2) ^ 4 = (c ^ 2) ^ 190 * (1 + (c ^ 7)⁻¹) ^ 8 := by ring
  rw [this, hc2]
  have : (2 : ℝ) ^ 191 = 2 ^ 190 * 2 := by ring
  rw [this]
  exact mul_lt_mul_of_pos_left h8 (by positivity)

/-- Bound in terms of `t`. -/
theorem bound_t (A d : ℕ) : ∃ K : ℝ, ∀ t : ℕ,
    (A : ℝ) * ((t : ℝ) + 1) ^ d * ((2 : ℝ) ^ (44 * t) + (minSum t : ℝ)) + A ≤
      K * ((256 : ℝ) ^ (5.97 : ℝ)) ^ t := by
  set B := (256 : ℝ) ^ (5.97 : ℝ) with hB
  set M := Real.sqrt 2 ^ 95 * (1 + (Real.sqrt 2 ^ 7)⁻¹) ^ 2 with hM
  have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by norm_num)
  have hBpos : 0 < B := by linarith
  have hMpos : 0 < M := by positivity
  have hMB : M < B := M_lt_B
  have h44 : (2 : ℝ) ^ 44 < B := by
    apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    refine lt_of_lt_of_le ?_ B_pow_four
    norm_num
  obtain ⟨K1, hK1⟩ := poly_geom_bdd d (q := 2 ^ 44 / B) (by positivity)
    ((div_lt_one hBpos).2 h44)
  obtain ⟨K2, hK2⟩ := poly_geom_bdd d (q := M / B) (by positivity) ((div_lt_one hBpos).2 hMB)
  refine ⟨A * K1 + A * K2 + A, fun t => ?_⟩
  have hBt : 0 < B ^ t := by positivity
  have hA : (0 : ℝ) ≤ A := by positivity
  have e1 : ((t : ℝ) + 1) ^ d * (2 : ℝ) ^ (44 * t) ≤ K1 * B ^ t := by
    have := mul_le_mul_of_nonneg_right (hK1 t) hBt.le
    calc ((t : ℝ) + 1) ^ d * (2 : ℝ) ^ (44 * t)
        = ((t : ℝ) + 1) ^ d * (2 ^ 44 / B) ^ t * B ^ t := by
          rw [div_pow, pow_mul]; field_simp
      _ ≤ K1 * B ^ t := this
  have e2 : ((t : ℝ) + 1) ^ d * (minSum t : ℝ) ≤ K2 * B ^ t := by
    have := mul_le_mul_of_nonneg_right (hK2 t) hBt.le
    calc ((t : ℝ) + 1) ^ d * (minSum t : ℝ) ≤ ((t : ℝ) + 1) ^ d * M ^ t :=
          mul_le_mul_of_nonneg_left (minSum_le t) (by positivity)
      _ = ((t : ℝ) + 1) ^ d * (M / B) ^ t * B ^ t := by
          rw [div_pow]; field_simp
      _ ≤ K2 * B ^ t := this
  have e3 : (A : ℝ) ≤ A * B ^ t := le_mul_of_one_le_right hA (one_le_pow₀ hB1)
  have := mul_le_mul_of_nonneg_left e1 hA
  have := mul_le_mul_of_nonneg_left e2 hA
  nlinarith

/-- `256 ^ tOf n ≤ 256 (n + 2)`. -/
theorem pow_tOf_le (n : ℕ) : 256 ^ tOf n ≤ 256 * (n + 2) := by
  unfold tOf
  rcases le_or_gt n 1 with h | h
  · rw [Nat.clog_of_right_le_one h]; simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 256) (by norm_num) h
    have hpos := Nat.clog_pos (b := 256) (by norm_num) h
    rw [max_eq_right hpos]
    have : 256 ^ Nat.clog 256 n = 256 * 256 ^ (Nat.clog 256 n).pred := by
      rw [← pow_succ']; congr 1; rw [Nat.pred_eq_sub_one]; omega
    omega

theorem cost_isBigO (A d : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ,
      ((A * (tOf n + 1) ^ d * (2 ^ (44 * tOf n) + minSum (tOf n)) + A : ℕ) : ℝ) ≤
        C * ((n : ℝ) + 2) ^ (5.97 : ℝ) := by
  obtain ⟨K, hK⟩ := bound_t A d
  have hK0 : 0 ≤ K := by
    have := hK 0
    simp only [pow_zero, mul_one] at this
    refine le_trans ?_ this
    positivity
  refine ⟨K * (256 : ℝ) ^ (5.97 : ℝ), fun n => ?_⟩
  set t := tOf n
  have hN : ((256 : ℝ) ^ t) ≤ 256 * ((n : ℝ) + 2) := by exact_mod_cast pow_tOf_le n
  have hBt : ((256 : ℝ) ^ (5.97 : ℝ)) ^ t ≤ (256 : ℝ) ^ (5.97 : ℝ) * ((n : ℝ) + 2) ^ (5.97 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num),
      ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hN (by norm_num)
  push_cast
  calc _ ≤ K * ((256 : ℝ) ^ (5.97 : ℝ)) ^ t := hK t
    _ ≤ K * ((256 : ℝ) ^ (5.97 : ℝ) * ((n : ℝ) + 2) ^ (5.97 : ℝ)) :=
        mul_le_mul_of_nonneg_left hBt hK0
    _ = _ := by ring

end Lax158776Proofs.Asymptotics
