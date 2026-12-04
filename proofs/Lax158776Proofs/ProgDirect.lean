import Lax158776Proofs.ProgPrelude
import Lax158776Proofs.ModelFactored
import Lax158776Proofs.ModelDirect
import Lax158776Proofs.ModelClique

namespace Lax158776Proofs.ProgSem

open Lax158776Proofs.Machine Lax158776Proofs.Prog Lax158776Proofs.Model Ex

/-!
The direct evaluation in the program: its value is `Z_d` (as a residue) and its cost
is `O(t^d (2^(42 t) + 2^(48 t - 8 |S|)))`.
-/

namespace Direct

open Finset

/-- A bound on the cost of an expression whose loops have at most `M` iterations;
both branches of a conditional are counted. -/
def ub (M : ℕ) : Ex → ℕ
  | .lit _ => 1
  | .var _ => 1
  | .bin _ a b => ub M a + ub M b + 1
  | .inp a => ub M a + 1
  | .not a => ub M a + 1
  | .ite c a b => ub M c + 2 + ub M a + ub M b
  | .lett _ a b => ub M a + ub M b + 1
  | .sum _ n b => ub M n + 4 + M * (ub M b + 6)
  | .prod _ n b => ub M n + 4 + M * (ub M b + 6)

/-- Every loop reached from the environment `ρ` (in either branch of a conditional) has
at most `M` iterations. -/
def LoopOK (w : ℕ) (x : List ℕ) (M : ℕ) : Ex → (ℕ → ℕ) → Prop
  | .lit _, _ => True
  | .var _, _ => True
  | .bin _ a b, ρ => LoopOK w x M a ρ ∧ LoopOK w x M b ρ
  | .inp a, ρ => LoopOK w x M a ρ
  | .not a, ρ => LoopOK w x M a ρ
  | .ite c a b, ρ => LoopOK w x M c ρ ∧ LoopOK w x M a ρ ∧ LoopOK w x M b ρ
  | .lett y a b, ρ => LoopOK w x M a ρ ∧ LoopOK w x M b (Function.update ρ y (a.eval w x ρ))
  | .sum y n b, ρ => LoopOK w x M n ρ ∧ n.eval w x ρ ≤ M ∧
      ∀ i < n.eval w x ρ, LoopOK w x M b (Function.update ρ y i)
  | .prod y n b, ρ => LoopOK w x M n ρ ∧ n.eval w x ρ ≤ M ∧
      ∀ i < n.eval w x ρ, LoopOK w x M b (Function.update ρ y i)

/-- A sum of at most `M` terms, each at most `B`. -/
theorem sum_le_of {n M B : ℕ} {f : ℕ → ℕ} (hn : n ≤ M) (hf : ∀ i < n, f i ≤ B) :
    ∑ i ∈ range n, (f i + 6) ≤ M * (B + 6) := by
  calc ∑ i ∈ range n, (f i + 6) ≤ ∑ _i ∈ range n, (B + 6) :=
        Finset.sum_le_sum fun i hi => by have := hf i (mem_range.1 hi); omega
    _ = n * (B + 6) := by simp
    _ ≤ M * (B + 6) := Nat.mul_le_mul_right _ hn

/-- The cost is bounded by `ub` when the loops are short. -/
theorem cost_le_ub {w : ℕ} {x : List ℕ} {M : ℕ} :
    ∀ (e : Ex) (ρ : ℕ → ℕ), LoopOK w x M e ρ → e.cost w x ρ ≤ ub M e
  | .lit _, _, _ => le_rfl
  | .var _, _, _ => le_rfl
  | .bin _ a b, ρ, h => by
      have := cost_le_ub a ρ h.1; have := cost_le_ub b ρ h.2
      simp only [Ex.cost, ub]; omega
  | .inp a, ρ, h => by
      have := cost_le_ub a ρ h; simp only [Ex.cost, ub]; omega
  | .not a, ρ, h => by
      have := cost_le_ub a ρ h; simp only [Ex.cost, ub]; omega
  | .ite c a b, ρ, h => by
      have := cost_le_ub c ρ h.1; have := cost_le_ub a ρ h.2.1; have := cost_le_ub b ρ h.2.2
      simp only [Ex.cost, ub]; split_ifs <;> omega
  | .lett y a b, ρ, h => by
      have := cost_le_ub a ρ h.1; have := cost_le_ub b _ h.2
      simp only [Ex.cost, ub]; omega
  | .sum y n b, ρ, h => by
      have := cost_le_ub n ρ h.1
      have := sum_le_of h.2.1 fun i hi => cost_le_ub b _ (h.2.2 i hi)
      simp only [Ex.cost, ub]; omega
  | .prod y n b, ρ, h => by
      have := cost_le_ub n ρ h.1
      have := sum_le_of h.2.1 fun i hi => cost_le_ub b _ (h.2.2 i hi)
      simp only [Ex.cost, ub]; omega

/-- The number of nested loop levels. -/
def depth : Ex → ℕ
  | .lit _ => 0
  | .var _ => 0
  | .bin _ a b => max (depth a) (depth b)
  | .inp a => depth a
  | .not a => depth a
  | .ite c a b => max (depth c) (max (depth a) (depth b))
  | .lett _ a b => max (depth a) (depth b)
  | .sum _ n b => max (depth n) (depth b + 1)
  | .prod _ n b => max (depth n) (depth b + 1)

/-- `ub` grows at most like the `depth`-th power of the loop length. -/
theorem ub_le_pow {M : ℕ} (hM : 1 ≤ M) : ∀ e : Ex, ub M e ≤ M ^ depth e * ub 1 e
  | .lit _ => by simp [ub, depth]
  | .var _ => by simp [ub, depth]
  | .bin op a b => by
      have ha := ub_le_pow hM a; have hb := ub_le_pow hM b
      have h1 : M ^ depth a ≤ M ^ depth (.bin op a b) := Nat.pow_le_pow_right hM (le_max_left _ _)
      have h2 : M ^ depth b ≤ M ^ depth (.bin op a b) := Nat.pow_le_pow_right hM (le_max_right _ _)
      have h3 : 1 ≤ M ^ depth (.bin op a b) := Nat.one_le_pow _ _ hM
      simp only [ub] at ha hb ⊢
      nlinarith [Nat.mul_le_mul_right (ub 1 a) h1, Nat.mul_le_mul_right (ub 1 b) h2]
  | .inp a => by
      have ha := ub_le_pow hM a
      have h3 : 1 ≤ M ^ depth a := Nat.one_le_pow _ _ hM
      simp only [ub, depth] at ha ⊢; nlinarith
  | .not a => by
      have ha := ub_le_pow hM a
      have h3 : 1 ≤ M ^ depth a := Nat.one_le_pow _ _ hM
      simp only [ub, depth] at ha ⊢; nlinarith
  | .ite c a b => by
      have hc := ub_le_pow hM c; have ha := ub_le_pow hM a; have hb := ub_le_pow hM b
      have h0 : M ^ depth c ≤ M ^ depth (.ite c a b) :=
        Nat.pow_le_pow_right hM (le_max_left _ _)
      have h1 : M ^ depth a ≤ M ^ depth (.ite c a b) :=
        Nat.pow_le_pow_right hM (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 : M ^ depth b ≤ M ^ depth (.ite c a b) :=
        Nat.pow_le_pow_right hM (le_trans (le_max_right _ _) (le_max_right _ _))
      have h3 : 1 ≤ M ^ depth (.ite c a b) := Nat.one_le_pow _ _ hM
      simp only [ub] at hc ha hb ⊢
      nlinarith [Nat.mul_le_mul_right (ub 1 a) h1, Nat.mul_le_mul_right (ub 1 b) h2,
        Nat.mul_le_mul_right (ub 1 c) h0]
  | .lett y a b => by
      have ha := ub_le_pow hM a; have hb := ub_le_pow hM b
      have h1 : M ^ depth a ≤ M ^ depth (.lett y a b) := Nat.pow_le_pow_right hM (le_max_left _ _)
      have h2 : M ^ depth b ≤ M ^ depth (.lett y a b) := Nat.pow_le_pow_right hM (le_max_right _ _)
      have h3 : 1 ≤ M ^ depth (.lett y a b) := Nat.one_le_pow _ _ hM
      simp only [ub] at ha hb ⊢
      nlinarith [Nat.mul_le_mul_right (ub 1 a) h1, Nat.mul_le_mul_right (ub 1 b) h2]
  | .sum y n b => by
      have hn := ub_le_pow hM n; have hb := ub_le_pow hM b
      have h1 : M ^ depth n ≤ M ^ depth (.sum y n b) := Nat.pow_le_pow_right hM (le_max_left _ _)
      have h2 : M * M ^ depth b ≤ M ^ depth (.sum y n b) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hM (le_max_right _ _)
      have h3 : M ≤ M ^ depth (.sum y n b) := le_trans (Nat.le_mul_of_pos_right _
        (Nat.one_le_pow _ _ hM)) h2
      have h4 : 1 ≤ M ^ depth (.sum y n b) := le_trans hM h3
      simp only [ub] at hn hb ⊢
      have := Nat.mul_le_mul_left M hb
      nlinarith [Nat.mul_le_mul_right (ub 1 n) h1, Nat.mul_le_mul_right (ub 1 b) h2]
  | .prod y n b => by
      have hn := ub_le_pow hM n; have hb := ub_le_pow hM b
      have h1 : M ^ depth n ≤ M ^ depth (.prod y n b) := Nat.pow_le_pow_right hM (le_max_left _ _)
      have h2 : M * M ^ depth b ≤ M ^ depth (.prod y n b) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hM (le_max_right _ _)
      have h3 : M ≤ M ^ depth (.prod y n b) := le_trans (Nat.le_mul_of_pos_right _
        (Nat.one_le_pow _ _ hM)) h2
      have h4 : 1 ≤ M ^ depth (.prod y n b) := le_trans hM h3
      simp only [ub] at hn hb ⊢
      have := Nat.mul_le_mul_left M hb
      nlinarith [Nat.mul_le_mul_right (ub 1 n) h1, Nat.mul_le_mul_right (ub 1 b) h2]


/-! ### Values -/

section Values

variable {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}

/-- A context stays a context after binding another variable to a word. -/
theorem ctx_upd (hc : Ctx G w t x ρ) (k : ℕ) (hk : k ≠ vn ∧ k ≠ vt ∧ k ≠ vN ∧ k ≠ vL)
    {v : ℕ} (hv : v < 2 ^ w) : Ctx G w t x (Function.update ρ k v) where
  input := hc.input
  t_pos := hc.t_pos
  n_le := hc.n_le
  w_ge := hc.w_ge
  vn := by rw [Function.update_of_ne hk.1.symm]; exact hc.vn
  vt := by rw [Function.update_of_ne hk.2.1.symm]; exact hc.vt
  vN := by rw [Function.update_of_ne hk.2.2.1.symm]; exact hc.vN
  vL := by rw [Function.update_of_ne hk.2.2.2.symm]; exact hc.vL
  lt := fun j => by
    rcases eq_or_ne j k with rfl | h
    · rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne h]; exact hc.lt j

/-- Strings of `2 t` digits are words. -/
theorem big_lt (hc : Ctx G w t x ρ) : 256 ^ (2 * t) < 2 ^ w := by
  have h := hc.w_ge
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- Powers of 256 up to `2 t` are strings. -/
theorem pow_le_big {k t : ℕ} (hk : k ≤ 2 * t) : 256 ^ k ≤ 256 ^ (2 * t) :=
  Nat.pow_le_pow_right (by norm_num) hk

/-- A radix is at most 256. -/
theorem radix_le (S s w' i : ℕ) : radix S s w' i ≤ 256 := by
  unfold radix; split_ifs <;> norm_num

/-- A product of radices is at most a power of 256. -/
theorem prod_radix_le (S s w' k : ℕ) : ∏ j ∈ range k, radix S s w' j ≤ 256 ^ k := by
  calc ∏ j ∈ range k, radix S s w' j ≤ ∏ _j ∈ range k, 256 :=
        Finset.prod_le_prod' fun j _ => radix_le S s w' j
    _ = 256 ^ k := by simp

/-- The radix macro. -/
theorem eval_radixE (hc : Ctx G w t x ρ) {I : Ex} (hI : I.eval w x ρ < 2 * t) :
    (radixE I).eval w x ρ = radix (ρ vS) (ρ vs) (ρ vw') (I.eval w x ρ) := by
  have hw := hc.w_ge
  have h8 : 8 ≤ w := by omega
  have h1 : 1 ≤ w := by omega
  have hb : (256 : ℕ) < 2 ^ w := lt_of_lt_of_le (by norm_num : (256 : ℕ) < 2 ^ 9)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  show (if (bitE (.var vS) I).eval w x ρ = 0 then _ else _) = _
  rw [eval_bitE (by omega), eval_ifEq h1 hc.lt, eval_digE h8 (by omega), eval_digE h8 (by omega)]
  simp only [Ex.eval, radix]
  rw [Nat.mod_eq_of_lt (by omega : 255 < 2 ^ w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : 256 < 2 ^ w)]
  by_cases h : (ρ vS).testBit (I.eval w x ρ) <;>
    by_cases h' : dig (ρ vs) (I.eval w x ρ) = dig (ρ vw') (I.eval w x ρ) <;> simp [h, h']
/-- The product of the first `I` radices. -/
theorem eval_prodRadix (hc : Ctx G w t x ρ) {I : Ex} (hI : I.eval w x ρ ≤ 2 * t) :
    (Ex.prod vj I (radixE (.var vj))).eval w x ρ =
      ∏ j ∈ range (I.eval w x ρ), radix (ρ vS) (ρ vs) (ρ vw') j := by
  have hb := big_lt hc
  have hw := hc.w_ge
  have key : ∀ i ∈ range (I.eval w x ρ), (radixE (.var vj)).eval w x (Function.update ρ vj i) =
      radix (ρ vS) (ρ vs) (ρ vw') i := by
    intro i hi
    have hi := mem_range.1 hi
    have hiw : i < 2 ^ w := lt_of_lt_of_le (by omega : i < 2 * t) (by
      calc 2 * t ≤ 2 ^ (2 * t) := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega))
    have hc' := ctx_upd hc vj (by decide) hiw
    rw [eval_radixE hc' (by simp only [Ex.eval, Function.update_self]; omega)]
    simp only [Ex.eval, Function.update_apply]
    simp
  show (∏ i ∈ range (I.eval w x ρ), (radixE (.var vj)).eval w x (Function.update ρ vj i)) %
    2 ^ w = _
  rw [Finset.prod_congr rfl key]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt ((prod_radix_le _ _ _ _).trans (pow_le_big hI)) hb)
/-- Facts about the word length in a context. -/
theorem wfacts (hc : Ctx G w t x ρ) : 8 ≤ w ∧ 1 ≤ w ∧ 16 * t + 64 ≤ w ∧ 512 ≤ 2 ^ w :=
  have h := hc.w_ge
  ⟨by omega, by omega, h, le_trans (by norm_num : (512 : ℕ) ≤ 2 ^ 9)
    (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- The mixed-radix digit macro. -/
theorem eval_zdigE (hc : Ctx G w t x ρ) {I : Ex} (hI : I.eval w x ρ < 2 * t) :
    (zdigE I).eval w x ρ = zdig (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ) := by
  rw [zdigE, eval_modE hc.lt, eval_radixE hc hI]
  show ρ vz / (Ex.prod vj I (radixE (.var vj))).eval w x ρ % _ = _
  rw [eval_prodRadix hc hI.le]
  rfl

/-- The skipping macro. -/
theorem eval_skipE (hc : Ctx G w t x ρ) {I : Ex} (hI : I.eval w x ρ < 2 * t) :
    (skipE I).eval w x ρ =
      if zdig (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ) < dig (ρ vs) (I.eval w x ρ) then
        zdig (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ)
      else zdig (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ) + 1 := by
  obtain ⟨h8, h1, hw, h512⟩ := wfacts hc
  have hz := Model.Direct.zdig_lt (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ)
  have hr := radix_le (ρ vS) (ρ vs) (ρ vw') (I.eval w x ρ)
  rw [skipE, eval_ifLt, eval_digE h8 (by omega)]
  simp only [plus, Ex.eval, Op.apply]
  rw [eval_zdigE hc hI, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : zdig (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ) + 1 < 2 ^ w)]

/-- The digit of `w` in the enumerated pair. -/
theorem eval_decWE (hc : Ctx G w t x ρ) {I : Ex} (hI : I.eval w x ρ < 2 * t) :
    (decWE I).eval w x ρ = (decDigit (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ)).1 := by
  obtain ⟨h8, h1, hw, h512⟩ := wfacts hc
  rw [decWE]
  simp only [Ex.eval]
  rw [eval_bitE (by omega), eval_ifEq h1 hc.lt, eval_digE h8 (by omega), eval_digE h8 (by omega),
    eval_skipE hc hI, eval_zdigE hc hI]
  simp only [Ex.eval, decDigit]
  by_cases h : (ρ vS).testBit (I.eval w x ρ) <;>
    by_cases h' : dig (ρ vs) (I.eval w x ρ) = dig (ρ vw') (I.eval w x ρ) <;> simp [h, h']
  split_ifs <;> rfl

/-- The digit of `s'` in the enumerated pair. -/
theorem eval_decSE (hc : Ctx G w t x ρ) {I : Ex} (hI : I.eval w x ρ < 2 * t) :
    (decSE I).eval w x ρ = (decDigit (ρ vS) (ρ vs) (ρ vw') (ρ vz) (I.eval w x ρ)).2 := by
  obtain ⟨h8, h1, hw, h512⟩ := wfacts hc
  rw [decSE]
  simp only [Ex.eval]
  rw [eval_bitE (by omega), eval_ifEq h1 hc.lt, eval_digE h8 (by omega), eval_digE h8 (by omega),
    eval_skipE hc hI, eval_zdigE hc hI]
  simp only [Ex.eval, decDigit]
  by_cases h : (ρ vS).testBit (I.eval w x ρ) <;>
    by_cases h' : dig (ρ vs) (I.eval w x ρ) = dig (ρ vw') (I.eval w x ρ) <;> simp [h, h']
  split_ifs <;> rfl
/-- The enumerated digits are digits. -/
theorem decDigit_lt (S s w' z i : ℕ) :
    (decDigit S s w' z i).1 < 256 ∧ (decDigit S s w' z i).2 < 256 := by
  have h1 := Model.Direct.zdig_lt S s w' z i
  have h2 := Model.Direct.dig_lt s i
  have h3 := Model.Direct.dig_lt w' i
  unfold decDigit
  unfold radix at h1
  split_ifs at h1 ⊢ <;> simp <;> omega

/-- Assembling `2 t` digits computed by a macro. -/
theorem eval_assemble (hc : Ctx G w t x ρ) {D : Ex} {e : ℕ → ℕ} (he : ∀ i < 2 * t, e i < 256)
    (hD : ∀ i < 2 * t, D.eval w x (Function.update ρ vk i) = e i) :
    (Ex.sum vk (.var vL) (times (pow256 (.var vk)) D)).eval w x ρ =
      ∑ i ∈ range (2 * t), 256 ^ i * e i := by
  obtain ⟨h8, h1, hw, h512⟩ := wfacts hc
  have hb := big_lt hc
  have key : ∀ i ∈ range (2 * t),
      (times (pow256 (.var vk)) D).eval w x (Function.update ρ vk i) = 256 ^ i * e i := by
    intro i hi
    have hi := mem_range.1 hi
    have hv : (Ex.var vk).eval w x (Function.update ρ vk i) = i := Function.update_self _ _ _
    simp only [times, Ex.eval, Op.apply]
    rw [← hv, eval_pow256 (by rw [hv]; omega), hv, hD i hi]
    refine Nat.mod_eq_of_lt (lt_of_lt_of_le ?_ hb.le)
    calc 256 ^ i * e i < 256 ^ i * 256 := Nat.mul_lt_mul_of_pos_left (he i hi) (by positivity)
      _ = 256 ^ (i + 1) := (pow_succ _ _).symm
      _ ≤ 256 ^ (2 * t) := pow_le_big (by omega)
  show (∑ i ∈ range (ρ vL), (times (pow256 (.var vk)) D).eval w x (Function.update ρ vk i)) %
    2 ^ w = _
  rw [hc.vL, Finset.sum_congr rfl key]
  exact Nat.mod_eq_of_lt (lt_trans (Model.Direct.num_spec (2 * t) e he).1 hb)
/-- The residue of an indicator. -/
theorem zv_iv (h1 : 1 ≤ w) (P : Prop) [Decidable P] :
    zv w (Lax158776.SwapDecomposition.iv P) = if P then 1 else 0 := by
  unfold zv Lax158776.SwapDecomposition.iv
  split_ifs
  · rw [Int.cast_one, ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  · simp

/-- `-1` as a residue. -/
theorem cast_negOne (ρ : ℕ → ℕ) : ((negOne.eval w x ρ : ℕ) : ZMod (2 ^ w)) = -1 := by
  simp only [negOne, Ex.eval, Nat.zero_mod, Nat.sub_zero]
  rw [Nat.cast_sub (Nat.one_le_two_pow), ZMod.natCast_self]
  simp

/-- A variable bound to a loop index, read back. -/
theorem upd_var (ρ : ℕ → ℕ) (y i : ℕ) : (Ex.var y).eval w x (Function.update ρ y i) = i :=
  Function.update_self _ _ _

/-- A loop index below `2 t` is a word. -/
theorem idx_lt (hc : Ctx G w t x ρ) {i : ℕ} (hi : i < 2 * t) : i < 2 ^ w := by
  have hw := hc.w_ge
  calc i < 2 * t := hi
    _ ≤ 2 ^ (2 * t) := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- One factor of the swap term macro, with the tests abstracted. -/
theorem kn_factor (h1 : 1 ≤ w) (b : Bool) (P Q : Prop) [Decidable P] [Decidable Q] (m : ℕ)
    (hm : ((m : ℕ) : ZMod (2 ^ w)) = -1) :
    (((if (if b = true then 1 else 0) = 0 then
        if (if P then 1 else 0) = 0 then
          if (if Q then 1 else 0) = 0 then 0 % 2 ^ w else m
        else if (if Q then 1 else 0) = 0 then 1 % 2 ^ w else 0 % 2 ^ w
      else if Q then 1 else 0 : ℕ) : ℕ) : ZMod (2 ^ w)) =
      ((if b = true then Lax158776.SwapDecomposition.iv Q
        else Lax158776.SwapDecomposition.iv P - Lax158776.SwapDecomposition.iv Q : ℤ) :
          ZMod (2 ^ w)) := by
  have h : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  cases b <;> by_cases hP : P <;> by_cases hQ : Q <;>
    simp [hP, hQ, h, hm, Lax158776.SwapDecomposition.iv]

/-- The swap term macro, as a residue. -/
theorem cast_eval_KNE (hc : Ctx G w t x ρ) :
    ((KNE.eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((KN (2 * t) (ρ vS) (ρ vs) (ρ vw) (ρ vs') (ρ vw') : ℤ) : ZMod (2 ^ w)) := by
  obtain ⟨h8, h1, hw, h512⟩ := wfacts hc
  rw [KNE, cast_eval_prod]
  simp only [Ex.eval]
  rw [hc.vL, KN, Int.cast_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have hI := upd_var (w := w) (x := x) ρ vi i
  have hb := eval_bitE (w := w) (x := x) (ρ := Function.update ρ vi i) (S := .var vS)
    (I := .var vi) (by rw [hI]; omega)
  have hd := fun X => eval_digE (w := w) (x := x) (ρ := Function.update ρ vi i) h8 (X := X)
    (I := .var vi) (by rw [hI]; omega)
  simp only [hb, hd, eval_iv2 h1 (ctx_upd hc vi (by decide) (idx_lt hc hi)).lt, zv_iv h1, hI]
  simp only [Ex.eval, Function.update_apply]
  simp only [show (vS = vi) = False by decide, show (vs = vi) = False by decide,
    show (vs' = vi) = False by decide, show (vw = vi) = False by decide,
    show (vw' = vi) = False by decide, if_false]
  exact kn_factor h1 _ _ _ _ (cast_negOne _)
/-- `lett` binds the value. -/
theorem eval_lett (y : ℕ) (a b : Ex) (ρ : ℕ → ℕ) :
    (Ex.lett y a b).eval w x ρ = b.eval w x (Function.update ρ y (a.eval w x ρ)) := rfl

/-- Reduction modulo `N`. -/
theorem eval_modN (hc : Ctx G w t x ρ) (y : ℕ) :
    (modE (.var y) (.var vN)).eval w x ρ = ρ y % 256 ^ t := by
  rw [eval_modE hc.lt]; simp only [Ex.eval]; rw [hc.vN]

/-- Division by `N`. -/
theorem eval_divN (hc : Ctx G w t x ρ) (y : ℕ) :
    (divE (.var y) (.var vN)).eval w x ρ = ρ y / 256 ^ t := by
  simp only [divE, Ex.eval, Op.apply]; rw [hc.vN]

/-- The quotient of a pair by `N` is a vertex number. -/
theorem div_le_N {t y : ℕ} (hy : y < 256 ^ (2 * t)) : y / 256 ^ t ≤ 256 ^ t := by
  rw [← Model.Direct.sq_pow] at hy
  exact (Nat.div_lt_of_lt_mul hy).le

/-- The remainder modulo `N` is a vertex number. -/
theorem mod_le_N (t y : ℕ) : y % 256 ^ t ≤ 256 ^ t := (Nat.mod_lt _ (by positivity)).le

/-- The 4-clique macro, as a residue. -/
theorem cast_eval_C4E (hc : Ctx G w t x ρ) {a b c d : Ex} (ha : a.eval w x ρ ≤ 256 ^ t)
    (hb : b.eval w x ρ ≤ 256 ^ t) (hc' : c.eval w x ρ ≤ 256 ^ t) (hd : d.eval w x ρ ≤ 256 ^ t) :
    (((C4E a b c d).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((C4 G (a.eval w x ρ) (b.eval w x ρ) (c.eval w x ρ) (d.eval w x ρ) : ℤ) : ZMod (2 ^ w)) := by
  simp only [C4E, cast_eval_times]
  rw [eval_adj hc ha hb, eval_adj hc ha hc', eval_adj hc ha hd, eval_adj hc hb hc',
    eval_adj hc hb hd, eval_adj hc hc' hd]
  simp only [cast_zv, C4, Int.cast_mul]

/-- The second inner sum, as a residue. -/
theorem cast_eval_secondE (hc : Ctx G w t x ρ) (ha : ρ va ≤ 256 ^ t) (hb : ρ vb ≤ 256 ^ t)
    (hc' : ρ vc ≤ 256 ^ t) (hd : ρ vd ≤ 256 ^ t) (hf : ρ vf ≤ 256 ^ t) :
    ((secondE.eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((second G t (ρ va) (ρ vb) (ρ vc) (ρ vd) (ρ vf) : ℤ) : ZMod (2 ^ w)) := by
  have hbig := big_lt hc
  rw [secondE, cast_eval_sum]
  simp only [Ex.eval]
  rw [hc.vN, second, Int.cast_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  have hew : e < 2 ^ w := lt_of_lt_of_le he (le_trans (pow_le_big (by omega)) hbig.le)
  have hce := ctx_upd hc ve (by decide) hew
  have h1 : (Ex.var va).eval w x (Function.update ρ ve e) ≤ 256 ^ t := by
    simp only [Ex.eval, Function.update_apply]; simpa using ha
  have h2 : (Ex.var vb).eval w x (Function.update ρ ve e) ≤ 256 ^ t := by
    simp only [Ex.eval, Function.update_apply]; simpa using hb
  have h3 : (Ex.var vc).eval w x (Function.update ρ ve e) ≤ 256 ^ t := by
    simp only [Ex.eval, Function.update_apply]; simpa using hc'
  have h4 : (Ex.var vd).eval w x (Function.update ρ ve e) ≤ 256 ^ t := by
    simp only [Ex.eval, Function.update_apply]; simpa using hd
  have h5 : (Ex.var vf).eval w x (Function.update ρ ve e) ≤ 256 ^ t := by
    simp only [Ex.eval, Function.update_apply]; simpa using hf
  have h6 : (Ex.var ve).eval w x (Function.update ρ ve e) ≤ 256 ^ t := by
    rw [upd_var]; exact he.le
  simp only [cast_eval_times]
  simp (disch := assumption) only [eval_adj hce, cast_zv]
  simp only [Ex.eval, Function.update_apply]
  simp
/-- The enumeration length is a word. -/
theorem radixProd_lt (hc : Ctx G w t x ρ) (S s w' : ℕ) : radixProd (2 * t) S s w' < 2 ^ w :=
  lt_of_le_of_lt (prod_radix_le S s w' (2 * t)) (big_lt hc)

/-- The first inner sum, as a residue. -/
theorem cast_eval_firstE (hc : Ctx G w t x ρ) (ha : ρ va < 256 ^ t) (hb : ρ vb < 256 ^ t)
    (hf : ρ vf < 256 ^ t) (hs : ρ vs = ρ va + 256 ^ t * ρ vb)
    (hw' : ρ vw' = ρ vc + 256 ^ t * ρ vd) :
    ((firstE.eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((first G t (ρ vS) (ρ va) (ρ vb) (ρ vc) (ρ vd) (ρ vf) : ℤ) : ZMod (2 ^ w)) := by
  have hbig := big_lt hc
  rw [firstE, cast_eval_sum, eval_radixProdE hc, first, ← hs, ← hw', Int.cast_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz := mem_range.1 hz
  have hcz := ctx_upd hc vz (by decide) (lt_trans hz (radixProd_lt hc _ _ _))
  have hW : (Ex.sum vk (.var vL) (times (pow256 (.var vk)) (decWE (.var vk)))).eval w x
      (Function.update ρ vz z) = (dec (2 * t) (ρ vS) (ρ vs) (ρ vw') z).1 := by
    refine eval_assemble hcz (fun i _ => (decDigit_lt _ _ _ _ _).1) fun i hi => ?_
    rw [eval_decWE (ctx_upd hcz vk (by decide) (idx_lt hc hi)) (by rw [upd_var]; exact hi)]
    simp only [upd_var, Function.update_apply]
    simp
  have hD1 : (dec (2 * t) (ρ vS) (ρ vs) (ρ vw') z).1 < 256 ^ (2 * t) :=
    (Model.Direct.num_spec (2 * t) _ fun i _ => (decDigit_lt (ρ vS) (ρ vs) (ρ vw') z i).1).1
  have hD2 : (dec (2 * t) (ρ vS) (ρ vs) (ρ vw') z).2 < 256 ^ (2 * t) :=
    (Model.Direct.num_spec (2 * t) _ fun i _ => (decDigit_lt (ρ vS) (ρ vs) (ρ vw') z i).2).1
  have hS' : ∀ D1, D1 < 256 ^ (2 * t) →
      (Ex.sum vk (.var vL) (times (pow256 (.var vk)) (decSE (.var vk)))).eval w x
      (Function.update (Function.update ρ vz z) vw D1) = (dec (2 * t) (ρ vS) (ρ vs) (ρ vw') z).2 := by
    intro D1 hD1
    have hcW := ctx_upd hcz vw (by decide) (lt_trans hD1 hbig)
    refine eval_assemble hcW (fun i _ => (decDigit_lt _ _ _ _ _).2) fun i hi => ?_
    rw [eval_decSE (ctx_upd hcW vk (by decide) (idx_lt hc hi)) (by rw [upd_var]; exact hi)]
    simp only [upd_var, Function.update_apply]
    simp
  rw [eval_lett, hW, eval_lett, hS' _ hD1]
  generalize (dec (2 * t) (ρ vS) (ρ vs) (ρ vw') z).1 = D1 at hD1 ⊢
  generalize (dec (2 * t) (ρ vS) (ρ vs) (ρ vw') z).2 = D2 at hD2 ⊢
  have hc2 := ctx_upd (ctx_upd hcz vw (by decide) (lt_trans hD1 hbig)) vs' (by decide)
    (lt_trans hD2 hbig)
  set ρ2 := Function.update (Function.update (Function.update ρ vz z) vw D1) vs' D2 with hρ2
  have l1 : ρ2 va = ρ va := by simp [hρ2]
  have l2 : ρ2 vb = ρ vb := by simp [hρ2]
  have l3 : ρ2 vf = ρ vf := by simp [hρ2]
  have l4 : ρ2 vw = D1 := by simp [hρ2]
  have l5 : ρ2 vs' = D2 := by simp [hρ2]
  have l6 : ρ2 vS = ρ vS := by simp [hρ2]
  have l7 : ρ2 vs = ρ vs := by simp [hρ2]
  have l8 : ρ2 vw' = ρ vw' := by simp [hρ2]
  simp only [cast_eval_times]
  rw [cast_eval_KNE hc2, cast_eval_C4E hc2 (by simp only [Ex.eval]; rw [l1]; exact ha.le)
    (by simp only [Ex.eval]; rw [l2]; exact hb.le)
    (by rw [eval_modN hc2]; exact mod_le_N _ _)
    (by rw [eval_divN hc2, l4]; exact div_le_N hD1),
    eval_adj hc2 (by rw [eval_modN hc2]; exact mod_le_N _ _)
      (by simp only [Ex.eval]; rw [l3]; exact hf.le),
    eval_adj hc2 (by rw [eval_divN hc2, l5]; exact div_le_N hD2)
      (by simp only [Ex.eval]; rw [l3]; exact hf.le)]
  rw [eval_modN hc2, eval_divN hc2, eval_modN hc2, eval_divN hc2]
  simp only [Ex.eval, cast_zv, Int.cast_mul, l1, l2, l3, l4, l5, l6, l7, l8]
/-- A conditional evaluates the chosen branch. -/
theorem eval_ite (c a b : Ex) (ρ : ℕ → ℕ) :
    (Ex.ite c a b).eval w x ρ = if c.eval w x ρ = 0 then a.eval w x ρ else b.eval w x ρ := rfl

/-- The pair `a + N b` of two vertex numbers. -/
theorem eval_pair (hc : Ctx G w t x ρ) (y z : ℕ) (hy : ρ y < 256 ^ t) (hz : ρ z < 256 ^ t) :
    (plus (.var y) (times (.var vN) (.var z))).eval w x ρ = ρ y + 256 ^ t * ρ z := by
  have hbig := big_lt hc
  have h : ρ y + 256 ^ t * ρ z < 256 ^ t * 256 ^ t := by nlinarith
  rw [Model.Direct.sq_pow] at h
  simp only [plus, times, Ex.eval, Op.apply]
  rw [hc.vN, Nat.mod_eq_of_lt (by omega : 256 ^ t * ρ z < 2 ^ w), Nat.mod_eq_of_lt (by omega)]

open Classical in
/-- The value of the direct evaluation for fixed `a, b, c', d', f`. -/
theorem cast_eval_directBody (hc : Ctx G w t x ρ) (ha : ρ va < 256 ^ t) (hb : ρ vb < 256 ^ t)
    (hc' : ρ vc < 256 ^ t) (hd : ρ vd < 256 ^ t) (hf : ρ vf < 256 ^ t) :
    (((Ex.lett vs (plus (.var va) (times (.var vN) (.var vb)))
      (.lett vw' (plus (.var vc) (times (.var vN) (.var vd)))
        (.ite agreeFailE (times firstE secondE) (.lit 0)))).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((if Agree (2 * t) (ρ vS) (ρ va + 256 ^ t * ρ vb) (ρ vc + 256 ^ t * ρ vd) then
        first G t (ρ vS) (ρ va) (ρ vb) (ρ vc) (ρ vd) (ρ vf) *
          second G t (ρ va) (ρ vb) (ρ vc) (ρ vd) (ρ vf) else 0 : ℤ) : ZMod (2 ^ w)) := by
  have hbig := big_lt hc
  have hs : ρ va + 256 ^ t * ρ vb < 256 ^ (2 * t) := by
    rw [← Model.Direct.sq_pow]; nlinarith
  have hw' : ρ vc + 256 ^ t * ρ vd < 256 ^ (2 * t) := by
    rw [← Model.Direct.sq_pow]; nlinarith
  rw [eval_lett, eval_pair hc _ _ ha hb]
  have hc1 := ctx_upd hc vs (by decide) (lt_trans hs hbig)
  rw [eval_lett, eval_pair hc1 _ _ (by simpa using hc') (by simpa using hd)]
  rw [Function.update_of_ne (by decide : vc ≠ vs), Function.update_of_ne (by decide : vd ≠ vs)]
  have hc2 := ctx_upd hc1 vw' (by decide) (lt_trans hw' hbig)
  set ρ2 := Function.update (Function.update ρ vs (ρ va + 256 ^ t * ρ vb)) vw'
    (ρ vc + 256 ^ t * ρ vd) with hρ2
  have l1 : ρ2 va = ρ va := by simp [hρ2]
  have l2 : ρ2 vb = ρ vb := by simp [hρ2]
  have l3 : ρ2 vc = ρ vc := by simp [hρ2]
  have l4 : ρ2 vd = ρ vd := by simp [hρ2]
  have l5 : ρ2 vf = ρ vf := by simp [hρ2]
  have l6 : ρ2 vS = ρ vS := by simp [hρ2]
  have l7 : ρ2 vs = ρ va + 256 ^ t * ρ vb := by simp [hρ2]
  have l8 : ρ2 vw' = ρ vc + 256 ^ t * ρ vd := by simp [hρ2]
  rw [eval_ite]
  have hA := eval_agreeFailE hc2
  rw [l6, l7, l8] at hA
  by_cases h : Agree (2 * t) (ρ vS) (ρ va + 256 ^ t * ρ vb) (ρ vc + 256 ^ t * ρ vd)
  · rw [if_pos (hA.2 h), if_pos h, cast_eval_times,
      cast_eval_firstE hc2 (by rw [l1]; exact ha) (by rw [l2]; exact hb) (by rw [l5]; exact hf)
        (by rw [l7, l1, l2]) (by rw [l8, l3, l4]),
      cast_eval_secondE hc2 (by rw [l1]; exact ha.le) (by rw [l2]; exact hb.le)
        (by rw [l3]; exact hc'.le) (by rw [l4]; exact hd.le) (by rw [l5]; exact hf.le),
      l1, l2, l3, l4, l5, l6, Int.cast_mul]
  · rw [if_neg (fun h' => h (hA.1 h')), if_neg h]
    simp [Ex.eval]

end Values

/-! ### Costs -/

section Costs

variable {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}

/-- The body of the enumeration loop in `firstE`. -/
def firstBody : Ex :=
  .lett vw (.sum vk (.var vL) (times (pow256 (.var vk)) (decWE (.var vk))))
    (.lett vs' (.sum vk (.var vL) (times (pow256 (.var vk)) (decSE (.var vk))))
      (times (times (times KNE
        (C4E (.var va) (.var vb) (modE (.var vw) (.var vN)) (divE (.var vw) (.var vN))))
        (adj (modE (.var vs') (.var vN)) (.var vf)))
        (adj (divE (.var vs') (.var vN)) (.var vf))))

/-- The loop bound of `firstE`. -/
def radixProdE : Ex := .prod vi (.var vL) (radixE (.var vi))

/-- `firstE` loops over the enumeration. -/
theorem firstE_eq : firstE = .sum vz radixProdE firstBody := rfl

/-- The loop of the agreement test is short. -/
theorem loop_agree (hc : Ctx G w t x ρ) : LoopOK w x (2 * t) agreeFailE ρ := by
  simp [LoopOK, agreeFailE, bitE, ifEq, digE, divE, pow2, pow256, times, minus, plus, Ex.eval, hc.vL]

/-- The loop computing the enumeration length is short. -/
theorem loop_radixProd (hc : Ctx G w t x ρ) : LoopOK w x (2 * t) radixProdE ρ := by
  simp [LoopOK, radixProdE, radixE, bitE, ifEq, digE, divE, pow2, pow256, times, minus, plus, Ex.eval, hc.vL]

/-- The loop of the second inner sum has `N` iterations. -/
theorem loop_second (hc : Ctx G w t x ρ) : LoopOK w x (256 ^ t) secondE ρ := by
  simp [LoopOK, secondE, adj, ifLt, times, minus, plus, Ex.eval, hc.vN]

/-- The loops of an enumeration step are short. -/
theorem loop_firstBody (hc : Ctx G w t x ρ) : LoopOK w x (2 * t) firstBody ρ := by
  simp [LoopOK, firstBody, KNE, C4E, adj, ifLt, decWE, decSE, skipE, zdigE, iv2, negOne, modE,
    radixE, bitE, ifEq, digE, divE, pow2, pow256, times, minus, plus, Ex.eval, hc.vL]
  intro i hi; omega

/-- A loop nest of depth `d` with loops of length at most `M ≥ 1`. -/
theorem cost_le_pow {M d : ℕ} (hM : 1 ≤ M) {e : Ex} (hd : depth e = d) (h : LoopOK w x M e ρ) :
    e.cost w x ρ ≤ M ^ d * ub 1 e := by
  have := ub_le_pow hM e
  rw [hd] at this
  exact (cost_le_ub e ρ h).trans this

/-- The cost of the agreement test. -/
theorem cost_agree (hc : Ctx G w t x ρ) : agreeFailE.cost w x ρ ≤ 2 * t * ub 1 agreeFailE := by
  have := cost_le_pow (d := 1) (by have := hc.t_pos; omega) (by decide) (loop_agree hc)
  simpa using this

/-- The cost of computing the enumeration length. -/
theorem cost_radixProd (hc : Ctx G w t x ρ) : radixProdE.cost w x ρ ≤ 2 * t * ub 1 radixProdE := by
  have := cost_le_pow (d := 1) (by have := hc.t_pos; omega) (by decide) (loop_radixProd hc)
  simpa using this

/-- The cost of one step of the enumeration. -/
theorem cost_firstBody (hc : Ctx G w t x ρ) :
    firstBody.cost w x ρ ≤ (2 * t) ^ 2 * ub 1 firstBody :=
  cost_le_pow (by have := hc.t_pos; omega) (by decide) (loop_firstBody hc)

/-- The cost of the second inner sum. -/
theorem cost_second (hc : Ctx G w t x ρ) : secondE.cost w x ρ ≤ 256 ^ t * ub 1 secondE := by
  have := cost_le_pow (d := 1) (Nat.one_le_pow _ _ (by norm_num)) (by decide) (loop_second hc)
  simpa using this

/-- The cost of the first inner sum. -/
theorem cost_first (hc : Ctx G w t x ρ) :
    firstE.cost w x ρ ≤ 2 * t * ub 1 radixProdE + 4 +
      radixProd (2 * t) (ρ vS) (ρ vs) (ρ vw') * ((2 * t) ^ 2 * ub 1 firstBody + 6) := by
  have h1 := cost_radixProd hc
  have h2 : ∑ z ∈ range (radixProdE.eval w x ρ),
      (firstBody.cost w x (Function.update ρ vz z) + 6) ≤
      radixProd (2 * t) (ρ vS) (ρ vs) (ρ vw') * ((2 * t) ^ 2 * ub 1 firstBody + 6) := by
    refine sum_le_of (le_of_eq (eval_radixProdE hc)) fun z hz => ?_
    rw [radixProdE, eval_radixProdE hc] at hz
    exact cost_firstBody (ctx_upd hc vz (by decide) (lt_trans hz (radixProd_lt hc _ _ _)))
  rw [firstE_eq]
  show radixProdE.cost w x ρ + 4 + ∑ z ∈ range (radixProdE.eval w x ρ),
      (firstBody.cost w x (Function.update ρ vz z) + 6) ≤ _
  omega
/-- The constant of the cost bound. -/
def Kc : ℕ := ub 1 agreeFailE + ub 1 radixProdE + ub 1 firstBody + ub 1 secondE + 30

/-- `lett` costs its two parts. -/
theorem cost_lett (y : ℕ) (a b : Ex) (ρ : ℕ → ℕ) : (Ex.lett y a b).cost w x ρ =
    a.cost w x ρ + b.cost w x (Function.update ρ y (a.eval w x ρ)) + 1 := rfl

/-- A conditional costs its test and the chosen branch. -/
theorem cost_ite (c a b : Ex) (ρ : ℕ → ℕ) : (Ex.ite c a b).cost w x ρ =
    c.cost w x ρ + 2 + if c.eval w x ρ = 0 then a.cost w x ρ else b.cost w x ρ := rfl

open Classical in
/-- The work of the direct evaluation at an agreeing pair `(s, w')`, beyond the constant. -/
noncomputable def Fd (t S s w' : ℕ) : ℕ :=
  if Agree (2 * t) S s w' then radixProd (2 * t) S s w' + 256 ^ t else 0

/-- The cost of the direct evaluation for fixed `a, b, c', d', f`. -/
theorem cost_directBody (hc : Ctx G w t x ρ) {S a b c d : ℕ} (hS : ρ vS = S) (ha' : ρ va = a)
    (hb' : ρ vb = b) (hc'' : ρ vc = c) (hd' : ρ vd = d) (ha : a < 256 ^ t) (hb : b < 256 ^ t)
    (hc' : c < 256 ^ t) (hd : d < 256 ^ t) :
    (Ex.lett vs (plus (.var va) (times (.var vN) (.var vb)))
      (.lett vw' (plus (.var vc) (times (.var vN) (.var vd)))
        (.ite agreeFailE (times firstE secondE) (.lit 0)))).cost w x ρ + 6 ≤
      100 * Kc * ((t + 1) ^ 2 * (1 + Fd t S (a + 256 ^ t * b) (c + 256 ^ t * d))) := by
  subst hS ha' hb' hc'' hd'
  rw [Fd]
  have hbig := big_lt hc
  have hs : ρ va + 256 ^ t * ρ vb < 256 ^ (2 * t) := by
    rw [← Model.Direct.sq_pow]; nlinarith
  have hw' : ρ vc + 256 ^ t * ρ vd < 256 ^ (2 * t) := by
    rw [← Model.Direct.sq_pow]; nlinarith
  rw [cost_lett, eval_pair hc _ _ ha hb]
  have hc1 := ctx_upd hc vs (by decide) (lt_trans hs hbig)
  rw [cost_lett, eval_pair hc1 _ _ (by simpa using hc') (by simpa using hd)]
  rw [Function.update_of_ne (by decide : vc ≠ vs), Function.update_of_ne (by decide : vd ≠ vs)]
  have hc2 := ctx_upd hc1 vw' (by decide) (lt_trans hw' hbig)
  set ρ2 := Function.update (Function.update ρ vs (ρ va + 256 ^ t * ρ vb)) vw'
    (ρ vc + 256 ^ t * ρ vd) with hρ2
  have l6 : ρ2 vS = ρ vS := by simp [hρ2]
  have l7 : ρ2 vs = ρ va + 256 ^ t * ρ vb := by simp [hρ2]
  have l8 : ρ2 vw' = ρ vc + 256 ^ t * ρ vd := by simp [hρ2]
  have hA := eval_agreeFailE hc2
  rw [l6, l7, l8] at hA
  have e1 : (plus (.var va) (times (.var vN) (.var vb))).cost w x ρ = 5 := rfl
  have e2 : (plus (.var vc) (times (.var vN) (.var vd))).cost w x
      (Function.update ρ vs (ρ va + 256 ^ t * ρ vb)) = 5 := rfl
  rw [e1, e2, cost_ite]
  have g1 := cost_agree hc2
  have hK : 30 ≤ Kc := by unfold Kc; omega
  have hK1 : ub 1 agreeFailE ≤ Kc := by unfold Kc; omega
  have hK2 : ub 1 radixProdE ≤ Kc := by unfold Kc; omega
  have hK3 : ub 1 firstBody ≤ Kc := by unfold Kc; omega
  have hK4 : ub 1 secondE ≤ Kc := by unfold Kc; omega
  have g2 := cost_first hc2
  have g3 := cost_second hc2
  rw [l6, l7, l8] at g2
  generalize ub 1 agreeFailE = u1 at *
  generalize ub 1 radixProdE = u2 at *
  generalize ub 1 firstBody = u3 at *
  generalize ub 1 secondE = u4 at *
  generalize Kc = K at *
  set X := (t + 1) ^ 2 with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hX2 : 2 * t ≤ 2 * X := by rw [hX]; nlinarith
  have hX3 : (2 * t) ^ 2 ≤ 4 * X := by rw [hX]; nlinarith
  have m1 : 2 * t * u1 ≤ 2 * (X * K) := by rw [← mul_assoc]; exact Nat.mul_le_mul hX2 hK1
  have m6 : K ≤ X * K := Nat.le_mul_of_pos_left K hX1
  by_cases h : Agree (2 * t) (ρ vS) (ρ va + 256 ^ t * ρ vb) (ρ vc + 256 ^ t * ρ vd)
  · rw [if_pos (hA.2 h), if_pos h]
    show 5 + (5 + (agreeFailE.cost w x ρ2 + 2 +
      (firstE.cost w x ρ2 + secondE.cost w x ρ2 + 1)) + 1) + 1 + 6 ≤ _
    generalize agreeFailE.cost w x ρ2 = c1 at g1 ⊢
    generalize firstE.cost w x ρ2 = c2 at g2 ⊢
    generalize secondE.cost w x ρ2 = c3 at g3 ⊢
    set R := radixProd (2 * t) (ρ vS) (ρ va + 256 ^ t * ρ vb) (ρ vc + 256 ^ t * ρ vd)
    clear_value R ρ2
    clear hA hc hc1 hc2 l6 l7 l8 hρ2
    have m2 : 2 * t * u2 ≤ 2 * (X * K) := by rw [← mul_assoc]; exact Nat.mul_le_mul hX2 hK2
    have m3 : (2 * t) ^ 2 * u3 + 6 ≤ 5 * (X * K) := by
      have := Nat.mul_le_mul hX3 hK3; nlinarith
    have m4 : R * ((2 * t) ^ 2 * u3 + 6) ≤ R * (5 * (X * K)) :=
      Nat.mul_le_mul_left _ m3
    have m5 : 256 ^ t * u4 ≤ 256 ^ t * (X * K) :=
      Nat.mul_le_mul_left _ (hK4.trans m6)
    have hrhs : 100 * K * (X * (1 + (R + 256 ^ t))) =
        100 * (X * K) + 100 * (R * (X * K)) + 100 * (256 ^ t * (X * K)) := by ring
    have hR : R * (5 * (X * K)) = 5 * (R * (X * K)) := by ring
    have hP : 30 ≤ X * K := le_trans hK m6
    rw [hrhs]
    rw [hR] at m4
    generalize R * (X * K) = Q at *
    generalize 256 ^ t * (X * K) = Q' at *
    generalize X * K = P at *
    clear hrhs hR
    omega
  · rw [if_neg (fun h' => h (hA.1 h')), if_neg h]
    show 5 + (5 + (agreeFailE.cost w x ρ2 + 2 + 1) + 1) + 1 + 6 ≤ _
    generalize agreeFailE.cost w x ρ2 = c1 at g1 ⊢
    clear hA hc hc1 hc2 l6 l7 l8 hρ2 g2 g3
    nlinarith
/-- A sum of at least one term, each at least one. -/
theorem one_le_sum_range {N : ℕ} {g : ℕ → ℕ} (hg : ∀ i < N, 1 ≤ g i) (hN : 1 ≤ N) :
    1 ≤ ∑ i ∈ range N, g i :=
  le_trans (hg 0 hN) (Finset.single_le_sum (fun i _ => Nat.zero_le (g i)) (mem_range.2 hN))

/-- A loop over vertex numbers whose body is bounded termwise. -/
theorem cost_level (hc : Ctx G w t x ρ) {y : ℕ} {b : Ex} {C : ℕ} {g : ℕ → ℕ} (hC : 11 ≤ C)
    (hg : ∀ i < 256 ^ t, 1 ≤ g i)
    (h : ∀ i < 256 ^ t, b.cost w x (Function.update ρ y i) + 6 ≤ C * g i) :
    (Ex.sum y (.var vN) b).cost w x ρ + 6 ≤ 2 * C * ∑ i ∈ range (256 ^ t), g i := by
  show 1 + 4 + ∑ i ∈ range (ρ vN), (b.cost w x (Function.update ρ y i) + 6) + 6 ≤ _
  rw [hc.vN]
  have h1 : ∑ i ∈ range (256 ^ t), (b.cost w x (Function.update ρ y i) + 6) ≤
      C * ∑ i ∈ range (256 ^ t), g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => h i (mem_range.1 hi)
  have h2 := one_le_sum_range hg (Nat.one_le_pow _ _ (by norm_num))
  nlinarith
/-- The loop nest of the direct evaluation. -/
theorem cost_nest (hc : Ctx G w t x ρ) :
    directE.cost w x ρ + 6 ≤ 2 * (2 * (2 * (2 * (2 * (100 * Kc))))) *
      ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
      ∑ d ∈ range (256 ^ t), ∑ _f ∈ range (256 ^ t),
        (t + 1) ^ 2 * (1 + Fd t (ρ vS) (a + 256 ^ t * b) (c + 256 ^ t * d)) := by
  have hC : 11 ≤ 100 * Kc := by unfold Kc; omega
  have hN1 : 1 ≤ 256 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have hNw : 256 ^ t < 2 ^ w := lt_of_le_of_lt (pow_le_big (by omega)) (big_lt hc)
  have hB : ∀ a b c d : ℕ, 1 ≤ (t + 1) ^ 2 * (1 + Fd t (ρ vS) (a + 256 ^ t * b) (c + 256 ^ t * d)) :=
    fun _ _ _ _ => Nat.succ_le_of_lt (by positivity)
  have hS1 := fun a b c d => one_le_sum_range (N := 256 ^ t) (fun _ _ => hB a b c d) hN1
  have hS2 := fun a b c => one_le_sum_range (fun d _ => hS1 a b c d) hN1
  have hS3 := fun a b => one_le_sum_range (fun c _ => hS2 a b c) hN1
  have hS4 := fun a => one_le_sum_range (fun b _ => hS3 a b) hN1
  rw [directE]
  refine cost_level hc (by omega) (fun a _ => hS4 a) fun a ha => ?_
  have hc1 := ctx_upd hc va (by decide) (ha.trans hNw)
  refine cost_level hc1 (by omega) (fun b _ => hS3 a b) fun b hb => ?_
  have hc2 := ctx_upd hc1 vb (by decide) (hb.trans hNw)
  refine cost_level hc2 (by omega) (fun c _ => hS2 a b c) fun c hc' => ?_
  have hc3 := ctx_upd hc2 vc (by decide) (hc'.trans hNw)
  refine cost_level hc3 (by omega) (fun d _ => hS1 a b c d) fun d hd => ?_
  have hc4 := ctx_upd hc3 vd (by decide) (hd.trans hNw)
  refine cost_level hc4 hC (fun _ _ => hB a b c d) fun f hf => ?_
  have hc5 := ctx_upd hc4 vf (by decide) (hf.trans hNw)
  exact cost_directBody hc5 (by simp) (by simp) (by simp) (by simp) (by simp) ha hb hc' hd

/-- Sums over pairs `(a, b)` of vertex numbers as sums over `a + N b`. -/
theorem sum_pairN (N : ℕ) (g : ℕ → ℕ) :
    ∑ a ∈ range N, ∑ b ∈ range N, g (a + N * b) = ∑ s ∈ range (N * N), g s := by
  have := Model.Direct.sum_pair N (fun a b => (g (a + N * b) : ℤ))
  simp only [Nat.mod_add_div] at this
  exact_mod_cast this

/-- The total work at agreeing pairs (Lemma 4). -/
theorem sum_Fd (t S : ℕ) :
    ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t), ∑ d ∈ range (256 ^ t),
      Fd t S (a + 256 ^ t * b) (c + 256 ^ t * d) ≤
      256 ^ (2 * (2 * t)) * 2 ^ (2 * t - pop (2 * t) S) +
        256 ^ (2 * (2 * t) - pop (2 * t) S) * 256 ^ t := by
  have e1 : ∀ a b, ∑ c ∈ range (256 ^ t), ∑ d ∈ range (256 ^ t),
      Fd t S (a + 256 ^ t * b) (c + 256 ^ t * d) =
      ∑ w' ∈ range (256 ^ t * 256 ^ t), Fd t S (a + 256 ^ t * b) w' :=
    fun a b => sum_pairN _ (Fd t S (a + 256 ^ t * b))
  simp only [e1]
  rw [sum_pairN _ (fun s => ∑ w' ∈ range (256 ^ t * 256 ^ t), Fd t S s w'),
    ← Finset.sum_product']
  classical
  have e2 : ∑ p ∈ range (256 ^ t * 256 ^ t) ×ˢ range (256 ^ t * 256 ^ t), Fd t S p.1 p.2 =
      ∑ p ∈ (range (256 ^ t * 256 ^ t) ×ˢ range (256 ^ t * 256 ^ t)).filter
        (fun p => Agree (2 * t) S p.1 p.2), (radixProd (2 * t) S p.1 p.2 + 256 ^ t) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold Fd
    congr
  rw [e2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  exact add_le_add (sum_radixProd_le t S) (Nat.mul_le_mul_right _ (card_agree_le t S))
/-- Powers of 256 are powers of 2. -/
theorem p256 (k : ℕ) : (256 : ℕ) ^ k = 2 ^ (8 * k) := by
  rw [pow_mul]; norm_num

/-- `|S| ≤ ℓ`. -/
theorem pop_le (ℓ S : ℕ) : pop ℓ S ≤ ℓ := by
  unfold pop
  exact (Finset.card_le_univ _).trans (by simp)

/-- The cost bound of the direct evaluation, with explicit constants. -/
theorem cost_directE_le (hc : Ctx G w t x ρ) :
    directE.cost w x ρ ≤ 6400 * Kc * (t + 1) ^ 2 *
      (2 ^ (42 * t) + 2 ^ (48 * t - 8 * pop (2 * t) (ρ vS))) := by
  have h1 := cost_nest hc
  have e : ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
      ∑ d ∈ range (256 ^ t), ∑ _f ∈ range (256 ^ t),
        (t + 1) ^ 2 * (1 + Fd t (ρ vS) (a + 256 ^ t * b) (c + 256 ^ t * d)) =
      256 ^ t * (t + 1) ^ 2 * (256 ^ t * (256 ^ t * (256 ^ t * 256 ^ t)) +
        ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
          ∑ d ∈ range (256 ^ t), Fd t (ρ vS) (a + 256 ^ t * b) (c + 256 ^ t * d)) := by
    simp only [Finset.sum_const, card_range, smul_eq_mul, mul_add, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [e] at h1
  have h2 := sum_Fd t (ρ vS)
  have hp := pop_le (2 * t) (ρ vS)
  generalize pop (2 * t) (ρ vS) = p at h2 hp ⊢
  generalize ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
    ∑ d ∈ range (256 ^ t), Fd t (ρ vS) (a + 256 ^ t * b) (c + 256 ^ t * d) = F at h1 h2
  have key : 256 ^ t * (256 ^ t * (256 ^ t * (256 ^ t * 256 ^ t)) + F) ≤
      2 * (2 ^ (42 * t) + 2 ^ (48 * t - 8 * p)) := by
    have k1 : 256 ^ t * (256 ^ t * (256 ^ t * (256 ^ t * 256 ^ t))) ≤ 2 ^ (42 * t) := by
      simp only [p256, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have k2 : 256 ^ t * (256 ^ (2 * (2 * t)) * 2 ^ (2 * t - p)) ≤ 2 ^ (42 * t) := by
      simp only [p256, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have k3 : 256 ^ t * (256 ^ (2 * (2 * t) - p) * 256 ^ t) = 2 ^ (48 * t - 8 * p) := by
      simp only [p256, ← pow_add]
      congr 1
      omega
    have k4 := Nat.mul_le_mul_left (256 ^ t) h2
    rw [mul_add] at k4
    rw [mul_add]; omega
  calc directE.cost w x ρ ≤ 2 * (2 * (2 * (2 * (2 * (100 * Kc))))) *
        (256 ^ t * (t + 1) ^ 2 * (256 ^ t * (256 ^ t * (256 ^ t * 256 ^ t)) + F)) := by omega
    _ = 3200 * Kc * (t + 1) ^ 2 * (256 ^ t * (256 ^ t * (256 ^ t * (256 ^ t * 256 ^ t)) + F)) := by
        ring
    _ ≤ 3200 * Kc * (t + 1) ^ 2 * (2 * (2 ^ (42 * t) + 2 ^ (48 * t - 8 * p))) :=
        Nat.mul_le_mul_left _ key
    _ = _ := by ring

end Costs

end Direct

open Direct

theorem eval_directE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) :
    ((directE.eval w x ρ : ℕ) : ZMod (2 ^ w)) = ((Zd G t (ρ vS) : ℤ) : ZMod (2 ^ w)) := by
  have hbig := big_lt hc
  have hNw : 256 ^ t < 2 ^ w := lt_of_le_of_lt (pow_le_big (by omega)) hbig
  rw [directE]
  simp only [cast_eval_sum, Ex.eval.eq_2]
  simp only [Function.update_apply, show (vN = va) = False by decide,
    show (vN = vb) = False by decide, show (vN = vc) = False by decide,
    show (vN = vd) = False by decide, if_false, hc.vN]
  rw [Zd]
  simp only [Int.cast_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c hc' => Finset.sum_congr rfl fun d hd =>
    Finset.sum_congr rfl fun f hf => ?_
  simp only [Finset.mem_range] at ha hb hc' hd hf
  have h5 := ctx_upd (ctx_upd (ctx_upd (ctx_upd (ctx_upd hc va (by decide) (ha.trans hNw)) vb
    (by decide) (hb.trans hNw)) vc (by decide) (hc'.trans hNw)) vd (by decide) (hd.trans hNw))
    vf (by decide) (hf.trans hNw)
  rw [cast_eval_directBody h5 (by simpa using ha) (by simpa using hb) (by simpa using hc')
    (by simpa using hd) (by simpa using hf)]
  split_ifs with h1 h2 h2 <;> simp_all

theorem cost_directE : ∃ A d : ℕ, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ}
    {ρ : ℕ → ℕ}, Ctx G w t x ρ →
      directE.cost w x ρ ≤ A * (t + 1) ^ d * (2 ^ (42 * t) + 2 ^ (48 * t - 8 * pop (2 * t) (ρ vS))) :=
  ⟨6400 * Kc, 2, fun hc => cost_directE_le hc⟩

end Lax158776Proofs.ProgSem
