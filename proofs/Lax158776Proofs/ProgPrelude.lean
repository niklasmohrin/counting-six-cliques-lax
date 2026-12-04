import Lax158776Proofs.Prog
import Lax158776Proofs.Model
import Lax158776.AdjacencyMatrix
import Lax158776Proofs.Asymptotics
import Lax489179.WordTime

/-!
The values of the program's macros.

Throughout, `ev e` is the value of `e` at word length `w` on input `x` in the
environment `ρ`. Signed quantities are represented by residues modulo `2 ^ w`:
`zv z = (z : ZMod (2 ^ w)).val`.
-/

namespace Lax158776Proofs.ProgSem

open Lax158776Proofs.Machine Lax158776Proofs.Prog Lax158776Proofs.Model Ex

/-- The residue of an integer modulo `2 ^ w`, as a word. -/
def zv (w : ℕ) (z : ℤ) : ℕ := (z : ZMod (2 ^ w)).val

section Macros

variable {w : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}

theorem eval_pow2 {a : Ex} (h : a.eval w x ρ < w) : (pow2 a).eval w x ρ = 2 ^ a.eval w x ρ := by
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [pow2, eval, Op.apply]
  rw [Nat.mod_eq_of_lt hw, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem eval_pow256 {i : Ex} (h : 8 * i.eval w x ρ < w) :
    (pow256 i).eval w x ρ = 256 ^ i.eval w x ρ := by
  have hl : 8 * i.eval w x ρ < 2 ^ w := lt_trans h Nat.lt_two_pow_self
  have h8 : (times (.lit 8) i).eval w x ρ = 8 * i.eval w x ρ := by
    simp only [times, eval, Op.apply]
    rcases Nat.eq_zero_or_pos (i.eval w x ρ) with h0 | h0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : 8 < 2 ^ w), Nat.mod_eq_of_lt hl]
  unfold pow256
  rw [eval_pow2 (by rwa [h8]), h8, pow_mul]
  norm_num

theorem eval_digE (hw : 8 ≤ w) {X I : Ex} (h : 8 * I.eval w x ρ < w) :
    (digE X I).eval w x ρ = dig (X.eval w x ρ) (I.eval w x ρ) := by
  have h255 : 255 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  simp only [digE, divE, eval, Op.apply]
  rw [eval_pow256 h, Nat.mod_eq_of_lt h255]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem eval_bitE {S I : Ex} (h : I.eval w x ρ < w) :
    (bitE S I).eval w x ρ = if (S.eval w x ρ).testBit (I.eval w x ρ) then 1 else 0 := by
  have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [bitE, divE, eval, Op.apply]
  rw [eval_pow2 h, Nat.mod_eq_of_lt hw]
  change _ &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (S.eval w x ρ / 2 ^ I.eval w x ρ) with h0 | h0 <;> simp [h0]

theorem eval_ifLt {a b c d : Ex} :
    (ifLt a b c d).eval w x ρ = if a.eval w x ρ < b.eval w x ρ then c.eval w x ρ else d.eval w x ρ := by
  simp only [ifLt, minus, eval, Op.apply]
  by_cases hab : a.eval w x ρ < b.eval w x ρ
  · have : ¬ b.eval w x ρ - a.eval w x ρ = 0 := by omega
    simp only [if_pos hab, this, if_false]
  · have : b.eval w x ρ - a.eval w x ρ = 0 := by omega
    simp only [if_neg hab, this, if_true]

theorem eval_modE {a b : Ex} (hρ : ∀ k, ρ k < 2 ^ w) :
    (modE a b).eval w x ρ = a.eval w x ρ % b.eval w x ρ := by
  have ha := eval_lt x a ρ hρ
  simp only [modE, minus, times, divE, eval, Op.apply]
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_div_le _ _) ha), Nat.mod_eq_sub_mul_div]

/-- Sums, products and sums of terms, read as residues. -/
theorem cast_eval_sum {y : ℕ} {n b : Ex} :
    (((Ex.sum y n b).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ∑ i ∈ Finset.range (n.eval w x ρ), ((b.eval w x (Function.update ρ y i) : ℕ) : ZMod (2 ^ w)) := by
  simp only [eval, ZMod.natCast_mod, Nat.cast_sum]

theorem cast_eval_prod {y : ℕ} {n b : Ex} :
    (((Ex.prod y n b).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ∏ i ∈ Finset.range (n.eval w x ρ), ((b.eval w x (Function.update ρ y i) : ℕ) : ZMod (2 ^ w)) := by
  simp only [eval, ZMod.natCast_mod, Nat.cast_prod]

theorem cast_eval_times {a b : Ex} :
    (((times a b).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((a.eval w x ρ : ℕ) : ZMod (2 ^ w)) * ((b.eval w x ρ : ℕ) : ZMod (2 ^ w)) := by
  simp only [times, eval, Op.apply, ZMod.natCast_mod, Nat.cast_mul]

theorem cast_zv (z : ℤ) : ((zv w z : ℕ) : ZMod (2 ^ w)) = (z : ZMod (2 ^ w)) := by
  exact ZMod.natCast_zmod_val _

end Macros

namespace Prelude

/-- `ifEq` on values below `2 ^ w`. -/
theorem eval_ifEq_of_lt {w : ℕ} {x : List ℕ} {ρ : ℕ → ℕ} {a b c d : Ex}
    (ha : a.eval w x ρ < 2 ^ w) (hb : b.eval w x ρ < 2 ^ w) :
    (ifEq a b c d).eval w x ρ = if a.eval w x ρ = b.eval w x ρ then c.eval w x ρ else d.eval w x ρ := by
  simp only [ifEq, plus, minus, eval, Op.apply]
  simp only [Nat.mod_eq_of_lt (by omega : eval w x a ρ - eval w x b ρ + (eval w x b ρ - eval w x a ρ) < 2 ^ w)]
  by_cases hab : a.eval w x ρ = b.eval w x ρ
  · have : a.eval w x ρ - b.eval w x ρ + (b.eval w x ρ - a.eval w x ρ) = 0 := by omega
    simp only [this, if_true]; rw [if_pos hab]
  · have : ¬ a.eval w x ρ - b.eval w x ρ + (b.eval w x ρ - a.eval w x ρ) = 0 := by omega
    simp only [hab, this, if_false]

/-- The residue of a natural number. -/
theorem zv_natCast (w k : ℕ) : zv w (k : ℤ) = k % 2 ^ w := by
  simp [zv, ZMod.val_natCast]

/-- Indexing a flattened list of blocks of equal length. -/
theorem getElem?_flatMap_const {α β : Type} {m : ℕ} (f : α → List β) (hf : ∀ a, (f a).length = m)
    (L : List α) (k j : ℕ) (hj : j < m) :
    (L.flatMap f)[m * k + j]? = L[k]?.bind fun a => (f a)[j]? := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [List.getElem?_append_left (by rw [hf]; omega)]; simp
    · rw [List.getElem?_append_right (by rw [hf]; nlinarith), hf,
        show m * (k + 1) + j - m = m * k + j by rw [Nat.mul_succ]; omega, ih]
      simp

/-- The adjacency matrix entries in the input. -/
theorem encode_getElem? {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : ℕ} (hu : u < n) (hv : v < n) :
    (Lax158776.AdjacencyMatrix.encode G)[1 + n * u + v]? =
      some (if G.Adj ⟨u, hu⟩ ⟨v, hv⟩ then 1 else 0) := by
  unfold Lax158776.AdjacencyMatrix.encode
  rw [show 1 + n * u + v = (n * u + v) + 1 by omega, List.getElem?_cons_succ,
    getElem?_flatMap_const _ (fun _ => by simp) _ _ _ hv]
  simp [hu, hv]

end Prelude

section Fixed
variable {w : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}

theorem eval_ifEq (_hw : 1 ≤ w) (hρ : ∀ k, ρ k < 2 ^ w) {a b c d : Ex} :
    (ifEq a b c d).eval w x ρ = if a.eval w x ρ = b.eval w x ρ then c.eval w x ρ else d.eval w x ρ :=
  Prelude.eval_ifEq_of_lt (eval_lt x a ρ hρ) (eval_lt x b ρ hρ)

theorem eval_iv2 (hw : 1 ≤ w) (hρ : ∀ k, ρ k < 2 ^ w) {a b c d : Ex} :
    (iv2 a b c d).eval w x ρ =
      zv w (Lax158776.SwapDecomposition.iv (a.eval w x ρ = b.eval w x ρ ∧ c.eval w x ρ = d.eval w x ρ)) := by
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h1 := Prelude.zv_natCast w 1
  have h0 := Prelude.zv_natCast w 0
  simp only [Nat.cast_one, Nat.cast_zero, Nat.mod_eq_of_lt hw1, Nat.zero_mod] at h1 h0
  rw [iv2, eval_ifEq hw hρ, eval_ifEq hw hρ]
  simp only [eval, Nat.mod_eq_of_lt hw1, Nat.zero_mod, Lax158776.SwapDecomposition.iv]
  split_ifs <;> simp_all

theorem eval_antiE (hw : 1 ≤ w) (hρ : ∀ k, ρ k < 2 ^ w) {g h a b : Ex} :
    (antiE g h a b).eval w x ρ =
      zv w (antiN (g.eval w x ρ) (h.eval w x ρ) (a.eval w x ρ) (b.eval w x ρ)) := by
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h1 := Prelude.zv_natCast w 1
  have h0 := Prelude.zv_natCast w 0
  simp only [Nat.cast_one, Nat.cast_zero, Nat.mod_eq_of_lt hw1, Nat.zero_mod] at h1 h0
  have hm : zv w (-1) = 2 ^ w - 1 := by
    unfold zv
    rw [Int.cast_neg, Int.cast_one, ZMod.neg_val, if_neg, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hw1]
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hw1, ZMod.val_zero] at this
    exact one_ne_zero this
  rw [antiE, eval_ifEq hw hρ, eval_ifEq hw hρ]
  simp only [eval, eval_iv2 hw hρ, negOne, Nat.mod_eq_of_lt hw1, Nat.zero_mod, antiN,
    Lax158776.SwapDecomposition.iv]
  split_ifs <;> simp_all
end Fixed

/-! ### The context of the program body -/

open Classical in
/-- The environment holds `n`, `t`, `N = 256 ^ t`, `ℓ = 2 t` in their variables, the
input is the adjacency matrix of `G` (under the classical decision procedure for
adjacency), and words are long enough: `n ≤ 256 ^ t`, `16 t + 64 ≤ w`. -/
structure Ctx {n : ℕ} (G : SimpleGraph (Fin n)) (w t : ℕ) (x : List ℕ) (ρ : ℕ → ℕ) : Prop where
  input : x = Lax158776.AdjacencyMatrix.encode G
  t_pos : 1 ≤ t
  n_le : n ≤ 256 ^ t
  w_ge : 16 * t + 64 ≤ w
  vn : ρ vn = n
  vt : ρ vt = t
  vN : ρ vN = 256 ^ t
  vL : ρ vL = 2 * t
  lt : ∀ k, ρ k < 2 ^ w

theorem eval_adj {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) {u v : Ex} (_hu : u.eval w x ρ ≤ 256 ^ t) (_hv : v.eval w x ρ ≤ 256 ^ t) :
    (adj u v).eval w x ρ = zv w (A G (u.eval w x ρ) (v.eval w x ρ)) := by
  classical
  obtain ⟨hx, -, hn, hw, hvn, -, -, -, -⟩ := hc
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [adj, eval_ifLt]
  simp only [eval, hvn]
  by_cases hu' : u.eval w x ρ < n
  · by_cases hv' : v.eval w x ρ < n
    · have h1 : n * u.eval w x ρ + v.eval w x ρ + 1 ≤ n * n := by nlinarith
      have h2 : n * n < 2 ^ w :=
        calc n * n ≤ 256 ^ t * 256 ^ t := Nat.mul_le_mul hn hn
          _ = 2 ^ (16 * t) := by
            rw [show 16 * t = 8 * t + 8 * t by ring, pow_add, pow_mul]; norm_num
          _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hget : x[1 + n * u.eval w x ρ + v.eval w x ρ]? = some (if G.Adj ⟨_, hu'⟩ ⟨_, hv'⟩ then 1 else 0) := by
        have h := Prelude.encode_getElem? G hu' hv'
        rwa [← hx] at h
      rw [if_pos hu', if_pos hv']
      simp only [plus, times, eval, Op.apply, hvn]
      rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt (by omega : n * u.eval w x ρ < 2 ^ w),
        Nat.mod_eq_of_lt (by omega : n * u.eval w x ρ + v.eval w x ρ < 2 ^ w),
        Nat.mod_eq_of_lt (by omega : 1 + (n * u.eval w x ρ + v.eval w x ρ) < 2 ^ w),
        ← add_assoc, hget, Option.getD_some]
      unfold A
      rw [dif_pos ⟨hu', hv'⟩]
      have h1 := Prelude.zv_natCast w 1
      have h0 := Prelude.zv_natCast w 0
      simp only [Nat.cast_one, Nat.cast_zero, Nat.mod_eq_of_lt hw1, Nat.zero_mod] at h1 h0
      split_ifs <;> simp [h1, h0, Nat.mod_eq_of_lt hw1]
    · rw [if_pos hu', if_neg hv']
      unfold A
      rw [dif_neg (by tauto)]
      simp [zv]
  · rw [if_neg hu']
    unfold A
    rw [dif_neg (by tauto)]
    simp [zv]


/-- The admissibility test of the factored evaluation. -/
theorem eval_admFailE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) : admFailE.eval w x ρ = 0 ↔ Adm (2 * t) (ρ vS) (ρ vg) (ρ vh) := by
  obtain ⟨-, -, -, hw, -, -, -, hvL, -⟩ := hc
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2t : 2 * t < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
  have key : ∀ i ∈ Finset.range (2 * t),
      (Ex.ite (bitE (.var vS) (.var vi))
        (ifLt (digE (.var vg) (.var vi)) (digE (.var vh) (.var vi)) (.lit 0) (.lit 1)) (.lit 0)).eval w x
          (Function.update ρ vi i) =
        if (ρ vS).testBit i = false ∧ ¬ dig (ρ vg) i < dig (ρ vh) i then 1 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hb : (Ex.var vi).eval w x (Function.update ρ vi i) < w := by simp [eval]; omega
    have hd : 8 * (Ex.var vi).eval w x (Function.update ρ vi i) < w := by simp [eval]; omega
    simp only [eval, eval_bitE hb, eval_ifLt, eval_digE (by omega : 8 ≤ w) hd]
    simp only [Function.update_self, Nat.zero_mod, Nat.mod_eq_of_lt hw1]
    by_cases hS : (ρ vS).testBit i <;> by_cases hl : dig (ρ vg) i < dig (ρ vh) i <;> simp [hS, hl]
  simp only [admFailE]
  rw [eval, eval, hvL, Finset.sum_congr rfl key]
  have hle : ∑ i ∈ Finset.range (2 * t),
      (if (ρ vS).testBit i = false ∧ ¬ dig (ρ vg) i < dig (ρ vh) i then 1 else 0) ≤ 2 * t :=
    calc _ ≤ ∑ i ∈ Finset.range (2 * t), 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
      _ = 2 * t := by simp
  rw [Nat.mod_eq_of_lt (by omega), Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi hS
    have := h i (Finset.mem_range.2 hi)
    simp only [hS, true_and, ite_eq_right_iff] at this
    by_contra hl
    exact absurd (this hl) (by norm_num)
  · intro h i hi
    rw [Finset.mem_range] at hi
    rw [if_neg]
    rintro ⟨hS, hl⟩
    exact hl (h i hi hS)

/-- The agreement test of the direct evaluation. -/
theorem eval_agreeFailE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) : agreeFailE.eval w x ρ = 0 ↔ Agree (2 * t) (ρ vS) (ρ vs) (ρ vw') := by
  obtain ⟨-, -, -, hw, -, -, -, hvL, hlt⟩ := hc
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2t : 2 * t < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
  have key : ∀ i ∈ Finset.range (2 * t),
      (Ex.ite (bitE (.var vS) (.var vi)) (.lit 0)
        (ifEq (digE (.var vs) (.var vi)) (digE (.var vw') (.var vi)) (.lit 0) (.lit 1))).eval w x
          (Function.update ρ vi i) =
        if (ρ vS).testBit i = true ∧ dig (ρ vs) i ≠ dig (ρ vw') i then 1 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hρ' := upd_lt hlt (by omega : i < 2 ^ w) vi
    have hb : (Ex.var vi).eval w x (Function.update ρ vi i) < w := by simp [eval]; omega
    have hd : 8 * (Ex.var vi).eval w x (Function.update ρ vi i) < w := by simp [eval]; omega
    simp only [eval, eval_bitE hb, Prelude.eval_ifEq_of_lt (eval_lt x _ _ hρ') (eval_lt x _ _ hρ'),
      eval_digE (by omega : 8 ≤ w) hd]
    simp only [Function.update_self, Nat.zero_mod, Nat.mod_eq_of_lt hw1]
    by_cases hS : (ρ vS).testBit i <;> by_cases hl : dig (ρ vs) i = dig (ρ vw') i <;> simp [hS, hl]
  simp only [agreeFailE]
  rw [eval, eval, hvL, Finset.sum_congr rfl key]
  have hle : ∑ i ∈ Finset.range (2 * t),
      (if (ρ vS).testBit i = true ∧ dig (ρ vs) i ≠ dig (ρ vw') i then 1 else 0) ≤ 2 * t :=
    calc _ ≤ ∑ i ∈ Finset.range (2 * t), 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
      _ = 2 * t := by simp
  rw [Nat.mod_eq_of_lt (by omega), Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi hS
    have := h i (Finset.mem_range.2 hi)
    simp only [hS, true_and, ite_eq_right_iff] at this
    by_contra hl
    exact absurd (this hl) (by norm_num)
  · intro h i hi
    rw [Finset.mem_range] at hi
    rw [if_neg]
    rintro ⟨hS, hl⟩
    exact hl (h i hi hS)

/-- The length of the enumeration of the support. -/
theorem eval_radixProdE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) :
    (Ex.prod vi (.var vL) (radixE (.var vi))).eval w x ρ = radixProd (2 * t) (ρ vS) (ρ vs) (ρ vw') := by
  obtain ⟨-, -, -, hw, -, -, -, hvL, hlt⟩ := hc
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h256 : 256 < 2 ^ w := lt_of_lt_of_le (by norm_num : 256 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2t : 2 * t < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
  have key : ∀ i ∈ Finset.range (2 * t),
      (radixE (.var vi)).eval w x (Function.update ρ vi i) = radix (ρ vS) (ρ vs) (ρ vw') i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hρ' := upd_lt hlt (by omega : i < 2 ^ w) vi
    have hb : (Ex.var vi).eval w x (Function.update ρ vi i) < w := by simp [eval]; omega
    have hd : 8 * (Ex.var vi).eval w x (Function.update ρ vi i) < w := by simp [eval]; omega
    simp only [radixE, eval, eval_bitE hb, Prelude.eval_ifEq_of_lt (eval_lt x _ _ hρ') (eval_lt x _ _ hρ'),
      eval_digE (by omega : 8 ≤ w) hd]
    simp only [Function.update_self, Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt h256,
      Nat.mod_eq_of_lt (by omega : 255 < 2 ^ w)]
    unfold radix
    by_cases hS : (ρ vS).testBit i <;> by_cases hl : dig (ρ vs) i = dig (ρ vw') i <;> simp [hS, hl]
  rw [eval, eval, hvL, Finset.prod_congr rfl key]
  apply Nat.mod_eq_of_lt
  calc radixProd (2 * t) (ρ vS) (ρ vs) (ρ vw') ≤ 256 ^ (2 * t) := by
        unfold radixProd
        simpa using Finset.prod_le_pow_card (Finset.range (2 * t)) (radix (ρ vS) (ρ vs) (ρ vw')) 256
          (fun i _ => by unfold radix; split_ifs <;> omega)
    _ = 2 ^ (16 * t) := by rw [show 16 * t = 8 * (2 * t) by ring, pow_mul (2 : ℕ) 8]; norm_num
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)


/-! ### The top level -/

open Lax158776Proofs.Asymptotics in
/-- The environment of the main part of the program on an `n`-vertex graph. -/
def bodyEnv (n : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => 0) vn n) vt0 (Nat.clog 256 n)) vt (tOf n)) vN (256 ^ tOf n)) vL (2 * tOf n)

namespace Prelude

open Lax158776Proofs.Asymptotics Lax489179.WordTime

/-- Words are long enough for the program's parameters. -/
theorem w_ge (n : ℕ) : 16 * tOf n + 64 ≤ wordLength 64 n := by
  unfold tOf wordLength
  have hL : 1 ≤ Nat.log2 (n + 2) := (Nat.le_log2 (by omega)).2 (by omega)
  rcases le_or_gt (Nat.clog 256 n) 1 with h | h
  · rw [max_eq_left h]; omega
  · have h1 : 1 < n := by
      by_contra hn
      rw [Nat.clog_of_right_le_one (by omega)] at h
      omega
    have h2 := Nat.pow_pred_clog_lt_self (b := 256) (by norm_num) h1
    rw [Nat.pred_eq_sub_one] at h2
    have h3 : 8 * (Nat.clog 256 n).pred ≤ Nat.log2 (n + 2) := by
      rw [Nat.le_log2 (by omega), pow_mul]
      norm_num
      omega
    rw [max_eq_right h.le]
    rw [Nat.pred_eq_sub_one] at h3
    omega

/-- `256 ^ t` is a word. -/
theorem pow_tOf_lt (n : ℕ) : 256 ^ tOf n < 2 ^ wordLength 64 n := by
  have h1 := pow_tOf_le n
  have h2 : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
  have h3 : 2 ^ 63 ≤ (2 ^ (Nat.log2 (n + 2) + 1)) ^ 63 :=
    Nat.pow_le_pow_left (Nat.le_self_pow (by omega) 2) 63
  have h4 : 2 ^ wordLength 64 n = (2 ^ (Nat.log2 (n + 2) + 1)) ^ 63 * 2 ^ (Nat.log2 (n + 2) + 1) := by
    rw [← pow_succ, ← pow_mul]; unfold wordLength; ring_nf
  rw [h4]
  calc 256 ^ tOf n ≤ 256 * (n + 2) := h1
    _ < 256 * 2 ^ (Nat.log2 (n + 2) + 1) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by norm_num) h3)

end Prelude

open Classical Lax158776Proofs.Asymptotics Lax489179.WordTime in
theorem ctx_body {n : ℕ} (G : SimpleGraph (Fin n)) :
    Ctx G (wordLength 64 n) (tOf n) (Lax158776.AdjacencyMatrix.encode G) (bodyEnv n) := by
  have hw := Prelude.w_ge n
  have hp := Prelude.pow_tOf_lt n
  have ht : 1 ≤ tOf n := le_max_left _ _
  have hc : Nat.clog 256 n ≤ tOf n := le_max_right _ _
  have hnle : n ≤ 256 ^ tOf n :=
    (Nat.le_pow_clog (by norm_num) n).trans (Nat.pow_le_pow_right (by norm_num) hc)
  have htlt : tOf n < 256 ^ tOf n := Nat.lt_pow_self (by norm_num)
  have h2t : 2 * tOf n < 2 ^ wordLength 64 n := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
  refine ⟨rfl, ht, hnle, hw, by simp [bodyEnv], by simp [bodyEnv], by simp [bodyEnv],
    by simp [bodyEnv], ?_⟩
  intro k
  simp only [bodyEnv, Function.update_apply]
  split_ifs <;> omega

namespace Prelude

/-- `clogE` computes `⌈log_256 n⌉`. -/
theorem eval_clogE {w n : ℕ} {x : List ℕ} {ρ : ℕ → ℕ} (hw : 64 ≤ w) (hρ : ρ vn = n)
    (hn : 8 * n < 2 ^ w) : clogE.eval w x ρ = Nat.clog 256 n := by
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hcl : Nat.clog 256 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.lt_pow_self (by norm_num)).le
  have key : ∀ j ∈ Finset.range n,
      (Ex.ite (divE (minus (.var vn) (.lit 1)) (pow256 (.var vj))) (.lit 0) (.lit 1)).eval w x
          (Function.update ρ vj j) = if j < Nat.clog 256 n then 1 else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hp : (pow256 (.var vj)).eval w x (Function.update ρ vj j) =
        if 8 * j < w then 256 ^ j else 0 := by
      split_ifs with h8
      · rw [eval_pow256 (by simpa [eval] using h8)]; simp [eval]
      · simp only [pow256, pow2, times, eval, Op.apply, Function.update_self]
        rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt (by omega : 8 < 2 ^ w),
          Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ w), one_mul]
        exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
    rw [eval]
    simp only [divE, minus, eval, Op.apply, hp, Function.update_of_ne (by decide : vn ≠ vj), hρ,
      Nat.mod_eq_of_lt hw1, Nat.zero_mod]
    simp only [Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 256)]
    by_cases h8 : 8 * j < w
    · simp only [h8, if_true]
      by_cases hl : 256 ^ j < n
      · have : ¬ (n - 1) / 256 ^ j = 0 := by
          rw [Nat.div_eq_zero_iff]; push Not; exact ⟨by positivity, by omega⟩
        simp [hl, this]
      · have : (n - 1) / 256 ^ j = 0 := by
          rw [Nat.div_eq_zero_iff]; right; omega
        simp [hl, this]
    · have hl : ¬ 256 ^ j < n := by
        have : 2 ^ w ≤ 256 ^ j := by
          rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      simp [h8, hl]
  simp only [clogE]
  rw [eval, eval, hρ, Finset.sum_congr rfl key, Finset.sum_boole]
  have : Finset.filter (fun j => j < Nat.clog 256 n) (Finset.range n) = Finset.range (Nat.clog 256 n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range, Nat.cast_id, Nat.mod_eq_of_lt (by omega)]


open Lax158776Proofs.Asymptotics Lax489179.WordTime

open Classical in
/-- The values of the `let`s of `prog`. -/
theorem prog_lets {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Ex.inp (.lit 0)).eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G) (fun _ => 0) = n ∧
    clogE.eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G)
      (Function.update (fun _ => 0) vn n) = Nat.clog 256 n ∧
    (Ex.ite (.var vt0) (.lit 1) (.var vt0)).eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G)
      (Function.update (Function.update (fun _ => 0) vn n) vt0 (Nat.clog 256 n)) = tOf n ∧
    (pow256 (.var vt)).eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G)
      (Function.update (Function.update (Function.update (fun _ => 0) vn n) vt0 (Nat.clog 256 n))
        vt (tOf n)) = 256 ^ tOf n ∧
    (times (.lit 2) (.var vt)).eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G)
      (Function.update (Function.update (Function.update (Function.update (fun _ => 0) vn n) vt0
        (Nat.clog 256 n)) vt (tOf n)) vN (256 ^ tOf n)) = 2 * tOf n := by
  have hc := ctx_body G
  have hw := hc.w_ge
  have hn := hc.n_le
  have h8n : 8 * n < 2 ^ wordLength 64 n :=
    calc 8 * n ≤ 2 ^ 3 * 2 ^ (8 * tOf n) := by rw [pow_mul]; norm_num; omega
      _ = 2 ^ (8 * tOf n + 3) := by rw [pow_add]; ring
      _ < 2 ^ wordLength 64 n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw1 : 1 < 2 ^ wordLength 64 n := Nat.one_lt_two_pow (by omega)
  set w := wordLength 64 n
  set x := Lax158776.AdjacencyMatrix.encode G
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  refine ⟨?_, eval_clogE (by omega) (by simp) h8n, ?_, ?_, ?_⟩
  · show (x[0 % 2 ^ w]?.getD 0) % 2 ^ w = n
    simp only [Nat.zero_mod, x, Lax158776.AdjacencyMatrix.encode, List.getElem?_cons_zero,
      Option.getD_some]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [eval]
    simp only [eval, Function.update_self, Nat.mod_eq_of_lt hw1, tOf]
    split_ifs with h <;> omega
  · rw [eval_pow256 (by simp only [eval, Function.update_self]; omega)]
    simp only [eval, Function.update_self]
  · simp only [eval, times, Op.apply, Function.update_of_ne (by decide : vt ≠ vN),
      Function.update_self]
    rw [Nat.mod_eq_of_lt (by omega : 2 < 2 ^ w), Nat.mod_eq_of_lt (by omega : 2 * tOf n < 2 ^ w)]

/-- The cost of `clogE`. -/
theorem cost_clogE {w n : ℕ} {x : List ℕ} {ρ : ℕ → ℕ} (hρ : ρ vn = n) :
    clogE.cost w x ρ = 18 * n + 5 := by
  simp [clogE, Ex.cost, divE, minus, pow256, pow2, times, eval, hρ]
  ring

end Prelude

open Classical Lax489179.WordTime in
theorem eval_prog_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    prog.eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G) (fun _ => 0) =
      mainE.eval (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G) (bodyEnv n) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := Prelude.prog_lets G
  rw [prog, Ex.eval.eq_7, e1, Ex.eval.eq_7, e2, Ex.eval.eq_7, e3, Ex.eval.eq_7, e4, Ex.eval.eq_7, e5]
  rfl

open Classical Lax489179.WordTime in
theorem cost_prog_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    prog.cost (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G) (fun _ => 0) ≤
      100 * (n + 1) + mainE.cost (wordLength 64 n) (Lax158776.AdjacencyMatrix.encode G) (bodyEnv n) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := Prelude.prog_lets G
  rw [prog, Ex.cost.eq_7, e1, Ex.cost.eq_7, e2, Ex.cost.eq_7, e3, Ex.cost.eq_7, e4, Ex.cost.eq_7, e5,
    Prelude.cost_clogE (n := n) (by simp)]
  have hb : Function.update (Function.update (Function.update (Function.update (Function.update
      (fun _ => 0) vn n) vt0 (Nat.clog 256 n)) vt (Asymptotics.tOf n)) vN
      (256 ^ Asymptotics.tOf n)) vL (2 * Asymptotics.tOf n) = bodyEnv n := rfl
  rw [hb]
  simp only [Ex.cost, pow256, pow2, times, ite_self]
  omega

end Lax158776Proofs.ProgSem
