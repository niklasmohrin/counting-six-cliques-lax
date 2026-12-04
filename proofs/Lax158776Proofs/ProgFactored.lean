import Lax158776Proofs.ProgPrelude
import Lax158776Proofs.ModelFactored
import Lax158776Proofs.ModelDirect
import Lax158776Proofs.ModelClique

namespace Lax158776Proofs.ProgSem

open Lax158776Proofs.Machine Lax158776Proofs.Prog Lax158776Proofs.Model Ex

/-!
The factored evaluation in the program: its value is `Z_f` (as a residue) and its cost
is `O(t^d (2^(42 t) + 2^(47 t + |S|)))`.
-/

namespace Factored

variable {w : ℕ} {x : List ℕ}

/-- Every value is a word, if the variables are. -/
theorem eval_lt : ∀ (E : Ex) (ρ : ℕ → ℕ), (∀ k, ρ k < 2 ^ w) → E.eval w x ρ < 2 ^ w
  | .lit _, _, _ => Nat.mod_lt _ (by positivity)
  | .var y, _, h => h y
  | .bin op a b, ρ, h => by
      have ha := eval_lt a ρ h
      cases op <;> simp only [Ex.eval, Op.apply]
      all_goals first
        | exact Nat.mod_lt _ (by positivity)
        | exact lt_of_le_of_lt (Nat.sub_le _ _) ha
        | exact lt_of_le_of_lt (Nat.div_le_self _ _) ha
        | exact lt_of_le_of_lt Nat.and_le_left ha
  | .inp _, _, _ => Nat.mod_lt _ (by positivity)
  | .not _, _, _ => by simp only [Ex.eval]; have := Nat.one_le_two_pow (n := w); omega
  | .ite c a b, ρ, h => by
      simp only [Ex.eval]; split
      · exact eval_lt a ρ h
      · exact eval_lt b ρ h
  | .lett y a b, ρ, h => by
      simp only [Ex.eval]; apply eval_lt b; intro k
      rcases eq_or_ne k y with rfl | hk
      · rw [Function.update_self]; exact eval_lt a ρ h
      · rw [Function.update_of_ne hk]; exact h k
  | .sum .., _, _ => Nat.mod_lt _ (by positivity)
  | .prod .., _, _ => Nat.mod_lt _ (by positivity)

/-- The context survives binding a loop variable to a word. -/
theorem Ctx.upd {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {k v : ℕ} (hk : 7 ≤ k) (hv : v < 2 ^ w) : Ctx G w t x (Function.update ρ k v) where
  input := hc.input
  t_pos := hc.t_pos
  n_le := hc.n_le
  w_ge := hc.w_ge
  vn := by rw [Function.update_of_ne (by simp only [vn]; omega)]; exact hc.vn
  vt := by rw [Function.update_of_ne (by simp only [vt]; omega)]; exact hc.vt
  vN := by rw [Function.update_of_ne (by simp only [vN]; omega)]; exact hc.vN
  vL := by rw [Function.update_of_ne (by simp only [vL]; omega)]; exact hc.vL
  lt := by
    intro j
    rcases eq_or_ne j k with rfl | hj
    · rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne hj]; exact hc.lt j

/-- `256 ^ k = 2 ^ (8 k)`. -/
theorem pow256_eq (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by
  rw [pow_mul]; norm_num

/-- Disjoint bits add without carries. -/
theorem add_eq_or (a b : ℕ) (h : Nat.land a b = 0) : a + b = a ||| b := by
  have ha : a < 2 ^ (a + b + 1) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : b < 2 ^ (a + b + 1) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hab : a + b < 2 ^ (a + b + 1) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := BitVec.add_eq_or_of_and_eq_zero (BitVec.ofNat (a + b + 1) a) (BitVec.ofNat (a + b + 1) b)
    (by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact h)
  have := congrArg BitVec.toNat this
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab] using this

/-- An expression does not read the variable `k`. -/
def Indep (w : ℕ) (x : List ℕ) (k : ℕ) (E : Ex) : Prop :=
  ∀ ρ v, E.eval w x (Function.update ρ k v) = E.eval w x ρ

/-- Literals read no variable. -/
theorem indep_lit {k m : ℕ} : Indep w x k (.lit m) := fun _ _ => rfl

/-- A variable other than `k` does not read `k`. -/
theorem indep_var {k y : ℕ} (h : y ≠ k) : Indep w x k (.var y) := fun ρ v => by
  simp only [Ex.eval, Function.update_of_ne h]

/-- Independence of a binary operation. -/
theorem indep_bin {k : ℕ} {op : Op} {a b : Ex} (ha : Indep w x k a) (hb : Indep w x k b) :
    Indep w x k (.bin op a b) := fun ρ v => by simp only [Ex.eval, ha ρ v, hb ρ v]

/-- The value of `mixE`. -/
theorem eval_mixE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {m σ g h : Ex} (hm : m.eval w x ρ ≤ 2 * t)
    (hσ : Indep w x vi σ) (hg : Indep w x vi g) (hh : Indep w x vi h) :
    (mixE m σ g h).eval w x ρ = mix (m.eval w x ρ) (σ.eval w x ρ) (g.eval w x ρ) (h.eval w x ρ) := by
  have hw := hc.w_ge
  have hbig : 256 ^ (2 * t) < 2 ^ w := by
    rw [pow256_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have key : ∀ i ∈ Finset.range (m.eval w x ρ),
      (times (pow256 (.var vi)) (.ite (bitE σ (.var vi)) (digE g (.var vi)) (digE h (.var vi)))).eval
        w x (Function.update ρ vi i) = 256 ^ i * pick (σ.eval w x ρ) (g.eval w x ρ) (h.eval w x ρ) i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hvi : (Ex.var vi).eval w x (Function.update ρ vi i) = i := by
      simp only [Ex.eval, Function.update_self]
    have h8 : 8 * (Ex.var vi).eval w x (Function.update ρ vi i) < w := by rw [hvi]; omega
    have h1 : (Ex.var vi).eval w x (Function.update ρ vi i) < w := by rw [hvi]; omega
    simp only [times, Ex.eval, Op.apply]
    rw [eval_pow256 h8, eval_bitE h1, eval_digE (by omega) h8, eval_digE (by omega) h8, hvi,
      hσ, hg, hh]
    have hp : 256 ^ i * pick (σ.eval w x ρ) (g.eval w x ρ) (h.eval w x ρ) i < 2 ^ w := by
      calc _ < 256 ^ i * 256 := Nat.mul_lt_mul_of_pos_left (Model.Factored.pick_lt _ _ _ _) (by positivity)
        _ = 256 ^ (i + 1) := (pow_succ _ _).symm
        _ ≤ 256 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < 2 ^ w := hbig
    rw [← Nat.mod_eq_of_lt hp]
    congr 2
    unfold pick
    cases (σ.eval w x ρ).testBit i <;> simp
  simp only [mixE, Ex.eval]
  rw [Finset.sum_congr rfl key]
  apply Nat.mod_eq_of_lt
  calc _ < 256 ^ m.eval w x ρ := Model.Factored.mix_lt _ _ _ _
    _ ≤ 256 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) hm
    _ < 2 ^ w := hbig

/-- `adj` as a residue. -/
theorem cast_adj {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {u v : Ex} (hu : u.eval w x ρ ≤ 256 ^ t) (hv : v.eval w x ρ ≤ 256 ^ t) :
    (((adj u v).eval w x ρ : ℕ) : ZMod (2 ^ w)) = ((A G (u.eval w x ρ) (v.eval w x ρ) : ℤ) : ZMod (2 ^ w)) := by
  rw [eval_adj hc hu hv, cast_zv]

/-- `UE` as a residue. -/
theorem cast_UE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {a b c d e : Ex} (ha : a.eval w x ρ ≤ 256 ^ t) (hb : b.eval w x ρ ≤ 256 ^ t)
    (hc' : c.eval w x ρ ≤ 256 ^ t) (hd : d.eval w x ρ ≤ 256 ^ t) (he : e.eval w x ρ ≤ 256 ^ t) :
    (((UE a b c d e).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((U G (a.eval w x ρ) (b.eval w x ρ) (c.eval w x ρ) (d.eval w x ρ) (e.eval w x ρ) : ℤ) :
        ZMod (2 ^ w)) := by
  simp only [UE, cast_eval_times, cast_adj hc ha hb, cast_adj hc ha hc', cast_adj hc ha hd,
    cast_adj hc hb hc', cast_adj hc hb hd, cast_adj hc hc' hd, cast_adj hc ha he, cast_adj hc hb he,
    U, Int.cast_mul]

/-- `wtLE` as a residue. -/
theorem cast_wtLE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {m S g h X Y : Ex} (hm : m.eval w x ρ ≤ 2 * t) (hS : Indep w x vi S) (hg : Indep w x vi g)
    (hh : Indep w x vi h) (hX : Indep w x vi X) (hY : Indep w x vi Y) :
    (((wtLE m S g h X Y).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((wtL (m.eval w x ρ) (S.eval w x ρ) (g.eval w x ρ) (h.eval w x ρ) (X.eval w x ρ)
        (Y.eval w x ρ) : ℤ) : ZMod (2 ^ w)) := by
  have hw := hc.w_ge
  rw [wtLE, cast_eval_prod, wtL, Int.cast_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hvi : (Ex.var vi).eval w x (Function.update ρ vi i) = i := by
    simp only [Ex.eval, Function.update_self]
  have h8 : 8 * (Ex.var vi).eval w x (Function.update ρ vi i) < w := by rw [hvi]; omega
  have h1 : (Ex.var vi).eval w x (Function.update ρ vi i) < w := by rw [hvi]; omega
  simp only [Ex.eval.eq_6]
  have hρ' : ∀ k, Function.update ρ vi i k < 2 ^ w :=
    (Ctx.upd hc (by decide) ((show i < w by omega).trans Nat.lt_two_pow_self)).lt
  rw [eval_bitE h1, eval_antiE (by omega) hρ', eval_iv2 (by omega) hρ']
  simp only [eval_digE (by omega : 8 ≤ w) h8, hvi, hS ρ i, hg ρ i, hh ρ i, hX ρ i, hY ρ i]
  cases (S.eval w x ρ).testBit i <;> simp [cast_zv]

/-- `wtRE` as a residue. -/
theorem cast_wtRE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {m S g h X Y : Ex} (hm : m.eval w x ρ ≤ 2 * t) (hS : Indep w x vi S) (hg : Indep w x vi g)
    (hh : Indep w x vi h) (hX : Indep w x vi X) (hY : Indep w x vi Y) :
    (((wtRE m S g h X Y).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((wtR (m.eval w x ρ) (S.eval w x ρ) (g.eval w x ρ) (h.eval w x ρ) (X.eval w x ρ)
        (Y.eval w x ρ) : ℤ) : ZMod (2 ^ w)) := by
  have hw := hc.w_ge
  rw [wtRE, cast_eval_prod, wtR, Int.cast_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hvi : (Ex.var vi).eval w x (Function.update ρ vi i) = i := by
    simp only [Ex.eval, Function.update_self]
  have h8 : 8 * (Ex.var vi).eval w x (Function.update ρ vi i) < w := by rw [hvi]; omega
  have h1 : (Ex.var vi).eval w x (Function.update ρ vi i) < w := by rw [hvi]; omega
  simp only [Ex.eval.eq_6]
  have hρ' : ∀ k, Function.update ρ vi i k < 2 ^ w :=
    (Ctx.upd hc (by decide) ((show i < w by omega).trans Nat.lt_two_pow_self)).lt
  rw [eval_bitE h1, eval_antiE (by omega) hρ', eval_iv2 (by omega) hρ']
  simp only [eval_digE (by omega : 8 ≤ w) h8, hvi, hS ρ i, hg ρ i, hh ρ i, hX ρ i, hY ρ i]
  cases (S.eval w x ρ).testBit i <;> simp [cast_zv]

/-- `256 ^ (2 t) = N ^ 2` is below the word size. -/
theorem big_lt {t : ℕ} (hw : 16 * t + 64 ≤ w) : 256 ^ t * 256 ^ t < 2 ^ w := by
  rw [← pow_add, pow256_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- `LsumE` as a residue. -/
theorem cast_LsumE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    (he : ρ ve < 256 ^ t) :
    ((LsumE.eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((Lsum G t (ρ vS) (ρ ve) (ρ vg) (ρ vh) : ℤ) : ZMod (2 ^ w)) := by
  have hw := hc.w_ge
  have hbig := big_lt hw
  have hNN : (256 : ℕ) ^ (2 * t) = 256 ^ t * 256 ^ t := by rw [two_mul, pow_add]
  have hL : (pow2 (.var vL)).eval w x ρ = 2 ^ (2 * t) := by
    rw [eval_pow2 (by simp only [Ex.eval, hc.vL]; omega)]; simp only [Ex.eval, hc.vL]
  rw [LsumE, cast_eval_sum, hL, Lsum, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.mem_range] at hσ
  have hσw : σ < 2 ^ w := lt_of_lt_of_le hσ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hc1 := Ctx.upd hc (k := vσ) (by decide) hσw
  have hM1 : mix (2 * t) σ (ρ vg) (ρ vh) < 256 ^ t * 256 ^ t :=
    hNN ▸ Model.Factored.mix_lt _ _ _ _
  have hM2 : mix (2 * t) σ (ρ vh) (ρ vg) < 256 ^ t * 256 ^ t :=
    hNN ▸ Model.Factored.mix_lt _ _ _ _
  have hX : (mixE (.var vL) (.var vσ) (.var vg) (.var vh)).eval w x (Function.update ρ vσ σ) =
      mix (2 * t) σ (ρ vg) (ρ vh) := by
    rw [eval_mixE hc1 (le_of_eq (by simp only [Ex.eval, hc1.vL])) (indep_var (by decide))
      (indep_var (by decide)) (indep_var (by decide))]
    simp [Ex.eval, hc.vL]
  have hc2 := Ctx.upd hc1 (k := vx) (by decide) (hM1.trans hbig)
  have hY : (mixE (.var vL) (.var vσ) (.var vh) (.var vg)).eval w x
      (Function.update (Function.update ρ vσ σ) vx (mix (2 * t) σ (ρ vg) (ρ vh))) =
      mix (2 * t) σ (ρ vh) (ρ vg) := by
    rw [eval_mixE hc2 (le_of_eq (by simp only [Ex.eval, hc2.vL])) (indep_var (by decide))
      (indep_var (by decide)) (indep_var (by decide))]
    simp [Ex.eval, hc.vL]
  have hc3 := Ctx.upd hc2 (k := vy) (by decide) (hM2.trans hbig)
  have hcond : (Ex.bin .and (.var vσ) (.var vS)).eval w x (Function.update ρ vσ σ) =
      Nat.land σ (ρ vS) := by
    simp [Ex.eval, Op.apply]
  rw [Ex.eval.eq_6, hcond]
  by_cases hl : Nat.land σ (ρ vS) = 0
  swap
  · rw [if_neg hl, if_neg hl]; simp [Ex.eval]
  rw [if_pos hl, if_pos hl, Ex.eval.eq_7, hX, Ex.eval.eq_7, hY]
  set ρ3 := Function.update (Function.update (Function.update ρ vσ σ) vx
    (mix (2 * t) σ (ρ vg) (ρ vh))) vy (mix (2 * t) σ (ρ vh) (ρ vg)) with hρ3
  have ex : (Ex.var vx).eval w x ρ3 = mix (2 * t) σ (ρ vg) (ρ vh) := by
    simp [ρ3, Ex.eval]
  have ey : (Ex.var vy).eval w x ρ3 = mix (2 * t) σ (ρ vh) (ρ vg) := by
    simp [ρ3, Ex.eval]
  have eN : (Ex.var vN).eval w x ρ3 = 256 ^ t := hc3.vN
  have eL : (Ex.var vL).eval w x ρ3 = 2 * t := hc3.vL
  have ee : (Ex.var ve).eval w x ρ3 = ρ ve := by simp [ρ3, Ex.eval]
  have eS : (Ex.var vS).eval w x ρ3 = ρ vS := by simp [ρ3, Ex.eval]
  have eg : (Ex.var vg).eval w x ρ3 = ρ vg := by simp [ρ3, Ex.eval]
  have eh : (Ex.var vh).eval w x ρ3 = ρ vh := by simp [ρ3, Ex.eval]
  have emx : (modE (.var vx) (.var vN)).eval w x ρ3 = mix (2 * t) σ (ρ vg) (ρ vh) % 256 ^ t := by
    rw [eval_modE hc3.lt, ex, eN]
  have emy : (modE (.var vy) (.var vN)).eval w x ρ3 = mix (2 * t) σ (ρ vh) (ρ vg) % 256 ^ t := by
    rw [eval_modE hc3.lt, ey, eN]
  have edx : (divE (.var vx) (.var vN)).eval w x ρ3 = mix (2 * t) σ (ρ vg) (ρ vh) / 256 ^ t := by
    rw [divE, Ex.eval.eq_3, ex, eN]; rfl
  have edy : (divE (.var vy) (.var vN)).eval w x ρ3 = mix (2 * t) σ (ρ vh) (ρ vg) / 256 ^ t := by
    rw [divE, Ex.eval.eq_3, ey, eN]; rfl
  have hpos : 0 < 256 ^ t := by positivity
  rw [cast_eval_times,
    cast_UE hc3 (by rw [emx]; exact (Nat.mod_lt _ hpos).le)
      (by rw [edx]; exact (Nat.div_lt_of_lt_mul hM1).le)
      (by rw [emy]; exact (Nat.mod_lt _ hpos).le)
      (by rw [edy]; exact (Nat.div_lt_of_lt_mul hM2).le) (by rw [ee]; exact he.le),
    cast_wtLE hc3 (le_of_eq eL) (indep_var (by decide)) (indep_var (by decide))
      (indep_var (by decide)) (indep_var (by decide)) (indep_var (by decide)),
    emx, emy, edx, edy, ee, eL, eS, eg, eh, ex, ey, Int.cast_mul]

/-- An expression reads no variable from `vσ = 10` on. -/
def Low (w : ℕ) (x : List ℕ) (E : Ex) : Prop := ∀ k, 10 ≤ k → Indep w x k E

/-- Literals are low. -/
theorem low_lit {m : ℕ} : Low w x (.lit m) := fun _ _ => indep_lit

/-- Variables below `vσ` are low. -/
theorem low_var {y : ℕ} (h : y < 10) : Low w x (.var y) := fun _ hk => indep_var (by omega)

/-- Lowness of a binary operation. -/
theorem low_bin {op : Op} {a b : Ex} (ha : Low w x a) (hb : Low w x b) : Low w x (.bin op a b) :=
  fun k hk => indep_bin (ha k hk) (hb k hk)

/-- `halfE` as a residue. -/
theorem cast_halfE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {S g h : Ex} (hS : Low w x S) (hg : Low w x g) (hh : Low w x h)
    (he : ρ ve < 256 ^ t) (hf : ρ vf < 256 ^ t) :
    (((halfE S g h).eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((half G t (S.eval w x ρ) (g.eval w x ρ) (h.eval w x ρ) (ρ ve) (ρ vf) : ℤ) :
        ZMod (2 ^ w)) := by
  have hw := hc.w_ge
  have hbig := big_lt hw
  have htt : (256 : ℕ) ^ t ≤ 256 ^ t * 256 ^ t := Nat.le_mul_of_pos_right _ (by positivity)
  have hT : (pow2 (.var vt)).eval w x ρ = 2 ^ t := by
    rw [eval_pow2 (by simp only [Ex.eval, hc.vt]; omega)]; simp only [Ex.eval, hc.vt]
  rw [halfE, cast_eval_sum, hT, half, Int.cast_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [Finset.mem_range] at hτ
  have hτw : τ < 2 ^ w := lt_of_lt_of_le hτ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hc1 := Ctx.upd hc (k := vτ) (by decide) hτw
  set Sv := S.eval w x ρ with hSv
  have hSlt : Sv < 2 ^ w := eval_lt S ρ hc.lt
  have hcond : (Ex.bin .and (.var vτ) S).eval w x (Function.update ρ vτ τ) = Nat.land τ Sv := by
    simp only [Ex.eval, Op.apply, Function.update_self, hS vτ (by decide) ρ τ, Sv]
  rw [Ex.eval.eq_6, hcond]
  by_cases hl : Nat.land τ Sv = 0
  swap
  · rw [if_neg hl, if_neg hl]; simp [Ex.eval]
  rw [if_pos hl, if_pos hl]
  have hor : Sv ||| τ < 2 ^ w := Nat.or_lt_two_pow hSlt hτw
  have hplus : (plus S (.var vτ)).eval w x (Function.update ρ vτ τ) = Sv ||| τ := by
    simp only [plus, Ex.eval, Op.apply, Function.update_self, hS vτ (by decide) ρ τ]
    rw [add_comm, add_eq_or τ Sv hl, Nat.lor_comm, Nat.mod_eq_of_lt hor]
  have hpi : Indep w x vi (plus S (.var vτ)) := indep_bin (hS vi (by decide)) (indep_var (by decide))
  have hM1 : mix t (Sv ||| τ) (g.eval w x ρ) (h.eval w x ρ) < 256 ^ t :=
    Model.Factored.mix_lt _ _ _ _
  have hM2 : mix t (Sv ||| τ) (h.eval w x ρ) (g.eval w x ρ) < 256 ^ t :=
    Model.Factored.mix_lt _ _ _ _
  have hX : (mixE (.var vt) (plus S (.var vτ)) g h).eval w x (Function.update ρ vτ τ) =
      mix t (Sv ||| τ) (g.eval w x ρ) (h.eval w x ρ) := by
    rw [eval_mixE hc1 (by simp only [Ex.eval, hc1.vt]; omega) hpi (hg vi (by decide))
      (hh vi (by decide)), hplus, hg vτ (by decide), hh vτ (by decide)]
    simp only [Ex.eval, hc1.vt]
  have hc2 := Ctx.upd hc1 (k := vx) (by decide) ((hM1.trans_le htt).trans hbig)
  have hpx : Indep w x vx (plus S (.var vτ)) :=
    indep_bin (hS vx (by decide)) (indep_var (by decide))
  have hY : (mixE (.var vt) (plus S (.var vτ)) h g).eval w x
      (Function.update (Function.update ρ vτ τ) vx (mix t (Sv ||| τ) (g.eval w x ρ) (h.eval w x ρ))) =
      mix t (Sv ||| τ) (h.eval w x ρ) (g.eval w x ρ) := by
    rw [eval_mixE hc2 (by simp only [Ex.eval, hc2.vt]; omega) hpi (hh vi (by decide))
      (hg vi (by decide)), hpx, hplus,
      hg vx (by decide), hh vx (by decide), hg vτ (by decide), hh vτ (by decide)]
    simp only [Ex.eval, hc2.vt]
  have hc3 := Ctx.upd hc2 (k := vy) (by decide) ((hM2.trans_le htt).trans hbig)
  rw [Ex.eval.eq_7, hX, Ex.eval.eq_7, hY]
  set ρ3 := Function.update (Function.update (Function.update ρ vτ τ) vx
    (mix t (Sv ||| τ) (g.eval w x ρ) (h.eval w x ρ))) vy
    (mix t (Sv ||| τ) (h.eval w x ρ) (g.eval w x ρ)) with hρ3
  have ex : (Ex.var vx).eval w x ρ3 = mix t (Sv ||| τ) (g.eval w x ρ) (h.eval w x ρ) := by
    simp [ρ3, Ex.eval]
  have ey : (Ex.var vy).eval w x ρ3 = mix t (Sv ||| τ) (h.eval w x ρ) (g.eval w x ρ) := by
    simp [ρ3, Ex.eval]
  have et : (Ex.var vt).eval w x ρ3 = t := hc3.vt
  have ee : (Ex.var ve).eval w x ρ3 = ρ ve := by simp [ρ3, Ex.eval]
  have ef : (Ex.var vf).eval w x ρ3 = ρ vf := by simp [ρ3, Ex.eval]
  have low3 : ∀ E : Ex, Low w x E → E.eval w x ρ3 = E.eval w x ρ := by
    intro E hE
    rw [hρ3, hE vy (by decide), hE vx (by decide), hE vτ (by decide)]
  rw [cast_eval_times, cast_eval_times, cast_eval_times,
    cast_adj hc3 (by rw [ex]; exact hM1.le) (by rw [ef]; exact hf.le),
    cast_adj hc3 (by rw [ey]; exact hM2.le) (by rw [ee]; exact he.le),
    cast_adj hc3 (by rw [ey]; exact hM2.le) (by rw [ef]; exact hf.le),
    cast_wtRE hc3 (by rw [et]; omega) (hS vi (by decide)) (hg vi (by decide)) (hh vi (by decide))
      (indep_var (by decide)) (indep_var (by decide)),
    ex, ey, ee, ef, et, low3 S hS, low3 g hg, low3 h hh]
  push_cast; ring

/-- `RsumE` as a residue. -/
theorem cast_RsumE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    (he : ρ ve < 256 ^ t) :
    ((RsumE.eval w x ρ : ℕ) : ZMod (2 ^ w)) =
      ((Rsum G t (ρ vS) (ρ ve) (ρ vg) (ρ vh) : ℤ) : ZMod (2 ^ w)) := by
  have hw := hc.w_ge
  have hbig := big_lt hw
  have hN : (Ex.var vN).eval w x ρ = 256 ^ t := hc.vN
  rw [RsumE, cast_eval_sum, hN, Rsum, Int.cast_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.mem_range] at hf
  have hfw : f < 2 ^ w :=
    hf.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hbig)
  have hc1 := Ctx.upd hc (k := vf) (by decide) hfw
  have ee : (Ex.var ve).eval w x (Function.update ρ vf f) = ρ ve := by simp [Ex.eval]
  have ef : (Ex.var vf).eval w x (Function.update ρ vf f) = f := by simp [Ex.eval]
  have he1 : Function.update ρ vf f ve = ρ ve := by simp
  have hf1 : Function.update ρ vf f vf = f := by simp
  have lS : Low w x (divE (.var vS) (pow2 (.var vt))) := by
    unfold divE pow2; exact low_bin (low_var (by decide)) (low_bin low_lit (low_var (by decide)))
  have lg : Low w x (divE (.var vg) (.var vN)) := by
    unfold divE; exact low_bin (low_var (by decide)) (low_var (by decide))
  have lh : Low w x (divE (.var vh) (.var vN)) := by
    unfold divE; exact low_bin (low_var (by decide)) (low_var (by decide))
  have eS : (divE (.var vS) (pow2 (.var vt))).eval w x (Function.update ρ vf f) = ρ vS / 2 ^ t := by
    rw [divE, Ex.eval.eq_3, eval_pow2 (by simp only [Ex.eval, hc1.vt]; omega)]
    simp [Ex.eval, Op.apply, hc.vt]
  have eg : (divE (.var vg) (.var vN)).eval w x (Function.update ρ vf f) = ρ vg / 256 ^ t := by
    rw [divE, Ex.eval.eq_3]; simp [Ex.eval, Op.apply, hc.vN]
  have eh : (divE (.var vh) (.var vN)).eval w x (Function.update ρ vf f) = ρ vh / 256 ^ t := by
    rw [divE, Ex.eval.eq_3]; simp [Ex.eval, Op.apply, hc.vN]
  rw [cast_eval_times, cast_eval_times,
    cast_adj hc1 (by rw [ee]; exact he.le) (by rw [ef]; exact hf.le),
    cast_halfE hc1 (low_var (by decide)) (low_var (by decide)) (low_var (by decide))
      (by rw [he1]; exact he) (by rw [hf1]; exact hf),
    cast_halfE hc1 lS lg lh (by rw [he1]; exact he) (by rw [hf1]; exact hf),
    eS, eg, eh, ee, ef, he1, hf1]
  simp [Ex.eval]

/-- `factoredE` as a residue. -/
theorem cast_factoredE {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) :
    ((factoredE.eval w x ρ : ℕ) : ZMod (2 ^ w)) = ((Zf G t (ρ vS) : ℤ) : ZMod (2 ^ w)) := by
  have hw := hc.w_ge
  have hbig := big_lt hw
  have hN : ∀ ρ' : ℕ → ℕ, Ctx G w t x ρ' → (Ex.var vN).eval w x ρ' = 256 ^ t := fun _ h => h.vN
  have hNN : ∀ ρ' : ℕ → ℕ, Ctx G w t x ρ' →
      (times (.var vN) (.var vN)).eval w x ρ' = 256 ^ t * 256 ^ t := by
    intro ρ' h
    simp only [times, Ex.eval, Op.apply, h.vN]; exact Nat.mod_eq_of_lt hbig
  have hNw : 256 ^ t < 2 ^ w := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hbig
  rw [factoredE, cast_eval_sum, hN ρ hc, Zf, Int.cast_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  have hc1 := Ctx.upd hc (k := ve) (by decide) (he.trans hNw)
  rw [cast_eval_sum, hNN _ hc1, Int.cast_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.mem_range] at hg
  have hc2 := Ctx.upd hc1 (k := vg) (by decide) (hg.trans hbig)
  rw [cast_eval_sum, hNN _ hc2, Int.cast_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_range] at hh
  have hc3 := Ctx.upd hc2 (k := vh) (by decide) (hh.trans hbig)
  set ρ3 := Function.update (Function.update (Function.update ρ ve e) vg g) vh h with hρ3
  have e3 : ρ3 ve = e := by simp [ρ3]
  have g3 : ρ3 vg = g := by simp [ρ3]
  have h3 : ρ3 vh = h := by simp [ρ3]
  have S3 : ρ3 vS = ρ vS := by simp [ρ3]
  have hadm := eval_admFailE hc3
  rw [g3, h3, S3] at hadm
  rw [Ex.eval.eq_6]
  by_cases hA : Adm (2 * t) (ρ vS) g h
  · rw [if_pos (hadm.2 hA), if_pos hA, cast_eval_times, cast_LsumE hc3 (by rw [e3]; exact he),
      cast_RsumE hc3 (by rw [e3]; exact he), e3, g3, h3, S3, Int.cast_mul]
  · rw [if_neg (fun h' => hA (hadm.1 h')), if_neg hA]
    simp [Ex.eval]


/-! ### Cost bounds -/

/-- `c` bounds the cost of `E` in every context with parameter `t`. -/
def CB (t : ℕ) (E : Ex) (c : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : ℕ) (x : List ℕ) (ρ : ℕ → ℕ),
    Ctx G w t x ρ → E.cost w x ρ ≤ c

/-- `M` bounds the value of `E` in every context with parameter `t`. -/
def NB (t : ℕ) (E : Ex) (M : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : ℕ) (x : List ℕ) (ρ : ℕ → ℕ),
    Ctx G w t x ρ → E.eval w x ρ ≤ M

/-- Cost of a literal. -/
theorem cb_lit {t m : ℕ} : CB t (.lit m) 1 := fun _ _ _ _ _ _ => le_rfl

/-- Cost of a variable. -/
theorem cb_var {t y : ℕ} : CB t (.var y) 1 := fun _ _ _ _ _ _ => le_rfl

/-- Cost of a binary operation. -/
theorem cb_bin {t ca cb : ℕ} {op : Op} {a b : Ex} (ha : CB t a ca) (hb : CB t b cb) :
    CB t (.bin op a b) (ca + cb + 1) := fun _ _ _ _ _ hc => by
  simp only [Ex.cost]; have := ha _ _ _ _ _ hc; have := hb _ _ _ _ _ hc; omega

/-- Cost of an input read. -/
theorem cb_inp {t ca : ℕ} {a : Ex} (ha : CB t a ca) : CB t (.inp a) (ca + 1) := fun _ _ _ _ _ hc => by
  simp only [Ex.cost]; have := ha _ _ _ _ _ hc; omega

/-- Cost of a conditional, bounded by both branches. -/
theorem cb_ite {t cc ca cb : ℕ} {c a b : Ex} (hc' : CB t c cc) (ha : CB t a ca) (hb : CB t b cb) :
    CB t (.ite c a b) (cc + 2 + (ca + cb)) := fun _ _ _ _ _ hc => by
  simp only [Ex.cost]; have := hc' _ _ _ _ _ hc; have := ha _ _ _ _ _ hc; have := hb _ _ _ _ _ hc; split <;> omega

/-- Cost of a `let` binding a loop-range variable. -/
theorem cb_lett {t ca cb y : ℕ} (hy : 7 ≤ y) {a b : Ex} (ha : CB t a ca) (hb : CB t b cb) :
    CB t (.lett y a b) (ca + cb + 1) := fun _ _ _ x _ hc => by
  simp only [Ex.cost]; have := ha _ _ _ _ _ hc; have := hb _ _ _ _ _ (Ctx.upd hc hy (eval_lt (x := x) a _ hc.lt)); omega

/-- The loop sum of costs. -/
theorem loop_le {t cb M y : ℕ} (hy : 7 ≤ y) {nE b : Ex} (hM : NB t nE M) (hb : CB t b cb)
    {n : ℕ} {G : SimpleGraph (Fin n)} {w : ℕ} {x : List ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ) :
    ∑ i ∈ Finset.range (nE.eval w x ρ), (b.cost w x (Function.update ρ y i) + 6) ≤ M * (cb + 6) := by
  calc _ ≤ ∑ i ∈ Finset.range (nE.eval w x ρ), (cb + 6) := Finset.sum_le_sum fun i hi => by
          have := hb _ _ _ _ _ (Ctx.upd hc hy ((Finset.mem_range.1 hi).trans (eval_lt nE _ hc.lt))); omega
    _ = nE.eval w x ρ * (cb + 6) := by simp
    _ ≤ M * (cb + 6) := Nat.mul_le_mul_right _ (hM _ _ _ _ _ hc)

/-- Cost of a sum with at most `M` iterations. -/
theorem cb_sum {t cn cb M y : ℕ} (hy : 7 ≤ y) {nE b : Ex} (hn : CB t nE cn) (hM : NB t nE M)
    (hb : CB t b cb) : CB t (.sum y nE b) (cn + 4 + M * (cb + 6)) := fun _ _ _ _ _ hc => by
  simp only [Ex.cost]; have := hn _ _ _ _ _ hc; have := loop_le hy hM hb hc; omega

/-- Monotonicity of cost bounds. -/
theorem cb_mono {t c c' : ℕ} {E : Ex} (h : CB t E c) (hle : c ≤ c') : CB t E c' :=
  fun _ _ _ _ _ hc => (h _ _ _ _ _ hc).trans hle

/-! Bounds of the shape `K (t + 1) X`. -/

/-- A constant bound has the shape `K (t + 1) X`. -/
theorem cb_lift {t K X : ℕ} {E : Ex} (h : CB t E K) (hX : 1 ≤ X) : CB t E (K * (t + 1) * X) :=
  cb_mono h (by
    have : 1 ≤ (t + 1) * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * ((t + 1) * X) := Nat.mul_le_mul_left _ this
      _ = _ := (mul_assoc _ _ _).symm)

/-- Binary operation, shaped bounds. -/
theorem cb_binF {t Ka Kb X : ℕ} {op : Op} {a b : Ex} (ha : CB t a (Ka * (t + 1) * X))
    (hb : CB t b (Kb * (t + 1) * X)) (hX : 1 ≤ X) :
    CB t (.bin op a b) ((Ka + Kb + 1) * (t + 1) * X) :=
  cb_mono (cb_bin ha hb) (by
    have : 1 ≤ (t + 1) * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith)

/-- Conditional, shaped bounds. -/
theorem cb_iteF {t Kc Ka Kb X : ℕ} {c a b : Ex} (hc' : CB t c (Kc * (t + 1) * X))
    (ha : CB t a (Ka * (t + 1) * X)) (hb : CB t b (Kb * (t + 1) * X)) (hX : 1 ≤ X) :
    CB t (.ite c a b) ((Kc + Ka + Kb + 2) * (t + 1) * X) :=
  cb_mono (cb_ite hc' ha hb) (by
    have : 1 ≤ (t + 1) * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith)

/-- `let`, shaped bounds. -/
theorem cb_lettF {t Ka Kb X y : ℕ} (hy : 7 ≤ y) {a b : Ex} (ha : CB t a (Ka * (t + 1) * X))
    (hb : CB t b (Kb * (t + 1) * X)) (hX : 1 ≤ X) :
    CB t (.lett y a b) ((Ka + Kb + 1) * (t + 1) * X) :=
  cb_mono (cb_lett hy ha hb) (by
    have : 1 ≤ (t + 1) * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith)

/-- A sum over at most `2 t` indices of a loop-free body. -/
theorem cb_sum_lin {t Kn Kb X y : ℕ} (hy : 7 ≤ y) {nE b : Ex} (hn : CB t nE Kn)
    (hM : NB t nE (2 * t)) (hb : CB t b Kb) (hX : 1 ≤ X) :
    CB t (.sum y nE b) ((Kn + 2 * Kb + 16) * (t + 1) * X) :=
  cb_mono (cb_sum hy hn hM hb) (by
    have h1 : (Kn + 2 * Kb + 16) * (t + 1) * 1 ≤ (Kn + 2 * Kb + 16) * (t + 1) * X :=
      Nat.mul_le_mul_left _ hX
    nlinarith)

/-- A sum over at most `M` indices of a shaped body. -/
theorem cb_sum_exp {t Kn Kb M X y : ℕ} (hy : 7 ≤ y) {nE b : Ex} (hn : CB t nE Kn)
    (hM : NB t nE M) (hb : CB t b (Kb * (t + 1) * X)) (hM1 : 1 ≤ M) (hX : 1 ≤ X) :
    CB t (.sum y nE b) ((Kn + Kb + 10) * (t + 1) * (M * X)) :=
  cb_mono (cb_sum hy hn hM hb) (by
    have h1 : 1 ≤ (t + 1) * (M * X) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 : M ≤ (t + 1) * (M * X) := by
      calc M = 1 * (M * 1) := by ring
        _ ≤ (t + 1) * (M * X) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hX)
    have h3 : Kn * 1 ≤ Kn * ((t + 1) * (M * X)) := Nat.mul_le_mul_left _ h1
    have h4 : 6 * M ≤ 6 * ((t + 1) * (M * X)) := Nat.mul_le_mul_left _ h2
    nlinarith)

/-- The value of `ℓ`. -/
theorem nb_vL {t : ℕ} : NB t (.var vL) (2 * t) := fun _ _ _ _ _ hc => le_of_eq hc.vL

/-- The value of `t`, at most `2 t`. -/
theorem nb_vt {t : ℕ} : NB t (.var vt) (2 * t) := fun _ _ _ _ _ hc => by
  show _ ≤ _; simp only [Ex.eval, hc.vt]; omega

/-- The value of `N`. -/
theorem nb_vN {t : ℕ} : NB t (.var vN) (256 ^ t) := fun _ _ _ _ _ hc => le_of_eq hc.vN

/-- The value of `2 ^ ℓ`. -/
theorem nb_pow2L {t : ℕ} : NB t (pow2 (.var vL)) (2 ^ (2 * t)) := fun _ _ _ _ _ hc => by
  have hw := hc.w_ge
  rw [eval_pow2 (by simp only [Ex.eval, hc.vL]; omega)]; simp only [Ex.eval, hc.vL]; rfl

/-- The value of `2 ^ t`. -/
theorem nb_pow2t {t : ℕ} : NB t (pow2 (.var vt)) (2 ^ t) := fun _ _ _ _ _ hc => by
  have hw := hc.w_ge
  rw [eval_pow2 (by simp only [Ex.eval, hc.vt]; omega)]; simp only [Ex.eval, hc.vt]; rfl

/-- Positivity of the shape factors. -/
theorem one_le_pos {X : ℕ} (h : X ≠ 0) : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr h

/-- Solve a loop-free cost goal `CB t E ?K`. -/
macro "cb_lf" : tactic => `(tactic| (repeat' (first
    | exact cb_lit | exact cb_var | apply cb_bin | apply cb_inp | apply cb_not
    | apply cb_ite)) <;> fail)

/-- Solve a cost goal `CB t E (?K * (t + 1) * X)`. -/
macro "cb_f" : tactic => `(tactic| (repeat' (first
    | exact one_le_pos (by positivity)
    | (apply cb_lift; cb_lf; exact one_le_pos (by positivity))
    | (apply cb_sum_lin; decide; cb_lf; (first | exact nb_vL | exact nb_vt); cb_lf;
        exact one_le_pos (by positivity))
    | (apply cb_prod_lin; decide; cb_lf; (first | exact nb_vL | exact nb_vt); cb_lf;
        exact one_le_pos (by positivity))
    | apply cb_binF
    | apply cb_iteF
    | (apply cb_lettF; decide)
    | (apply cb_sum_exp; decide; cb_lf; (first | exact nb_pow2L | exact nb_pow2t | exact nb_vN))))
    <;> fail)

/-- The admissibility test costs `O(t)`. -/
theorem cb_admFailE : ∃ K, ∀ t, CB t admFailE (K * (t + 1) * 1) :=
  ⟨_, fun t => by unfold admFailE; cb_f⟩

/-- `LsumE` costs `O(t 4 ^ t)`. -/
theorem cb_LsumE : ∃ K, ∀ t, CB t LsumE (K * (t + 1) * (2 ^ (2 * t) * 1)) :=
  ⟨_, fun t => by unfold LsumE; cb_f⟩

/-- `RsumE` costs `O(t N 2 ^ t)`. -/
theorem cb_RsumE : ∃ K, ∀ t, CB t RsumE (K * (t + 1) * (256 ^ t * (2 ^ t * 1))) :=
  ⟨_, fun t => by unfold RsumE; cb_f⟩
/-- The final polynomial estimate. -/
theorem poly_le (t a b c C E F Ka KL KR : ℕ) (f1 : 1 ≤ E) (f2 : a ≤ E) (f3 : a * (a * a) ≤ E)
    (f4 : a * (a * a * (a * a)) ≤ E) (f5 : a * C * c ≤ E) (f6 : a * C * (a * b) ≤ F) (f7 : a * C ≤ E) :
    5 + a * (13 + a * a * (13 + a * a * (Ka * (t + 1) * 1 + 9)) +
      C * (KL * (t + 1) * (c * 1) + KR * (t + 1) * (a * (b * 1)) + 1)) ≤
      (41 + Ka + KL + KR) * (t + 1) ^ 1 * (E + F) := by
  have h4 := Nat.mul_le_mul_right (Ka * (t + 1)) f4
  have h5 := Nat.mul_le_mul_right (KL * (t + 1)) f5
  have h6 := Nat.mul_le_mul_right (KR * (t + 1)) f6
  have hE : E ≤ (t + 1) * E := Nat.le_mul_of_pos_left _ (by omega)
  have hz1 := Nat.zero_le ((41 + Ka + KL + KR) * (t + 1) * F)
  have hz2 := Nat.zero_le ((41 + Ka + KL + KR) * t * E)
  have hz3 := Nat.zero_le ((Ka + KL + KR) * E)
  have hz4 := Nat.zero_le (KL * (t + 1) * F)
  have hz5 := Nat.zero_le (Ka * (t + 1) * F)
  have hz6 := Nat.zero_le (KR * (t + 1) * E)
  have hz7 := Nat.zero_le (KL * (t + 1) * E)
  have hz8 := Nat.zero_le (KR * (t + 1) * F)
  nlinarith

open Classical in
/-- The cost of the innermost body. -/
theorem cost_body {Ka KL KR : ℕ} (hKa : ∀ t, CB t admFailE (Ka * (t + 1) * 1))
    (hKL : ∀ t, CB t LsumE (KL * (t + 1) * (2 ^ (2 * t) * 1)))
    (hKR : ∀ t, CB t RsumE (KR * (t + 1) * (256 ^ t * (2 ^ t * 1))))
    {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℕ} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ) :
    (Ex.ite admFailE (times LsumE RsumE) (.lit 0)).cost w x ρ + 6 ≤
      (Ka * (t + 1) * 1 + 9) + if Adm (2 * t) (ρ vS) (ρ vg) (ρ vh) then
        KL * (t + 1) * (2 ^ (2 * t) * 1) + KR * (t + 1) * (256 ^ t * (2 ^ t * 1)) + 1 else 0 := by
  have h1 := hKa t _ _ _ _ _ hc
  have h2 := hKL t _ _ _ _ _ hc
  have h3 := hKR t _ _ _ _ _ hc
  rw [Ex.cost.eq_6]
  by_cases hA : Adm (2 * t) (ρ vS) (ρ vg) (ρ vh)
  · rw [if_pos ((eval_admFailE hc).2 hA), if_pos hA, times, Ex.cost.eq_3]; omega
  · rw [if_neg (fun h' => hA ((eval_admFailE hc).1 h')), if_neg hA, Ex.cost.eq_1]; omega

/-- A bound on the sums over `N ^ 2` pairs. -/
theorem cost_NN {t : ℕ} {n : ℕ} {G : SimpleGraph (Fin n)} {ρ : ℕ → ℕ} (hc : Ctx G w t x ρ)
    {y : ℕ} {b : Ex} {f : ℕ → ℕ}
    (hb : ∀ i < 256 ^ t * 256 ^ t, b.cost w x (Function.update ρ y i) + 6 ≤ f i) :
    (Ex.sum y (times (.var vN) (.var vN)) b).cost w x ρ ≤
      7 + ∑ i ∈ Finset.range (256 ^ t * 256 ^ t), f i := by
  have hNN : (times (.var vN) (.var vN)).eval w x ρ = 256 ^ t * 256 ^ t := by
    simp only [times, Ex.eval, Op.apply, hc.vN]; exact Nat.mod_eq_of_lt (big_lt hc.w_ge)
  rw [Ex.cost.eq_8, hNN]
  have : (times (.var vN) (.var vN)).cost w x ρ = 3 := rfl
  have := Finset.sum_le_sum fun i hi => hb i (Finset.mem_range.1 hi)
  omega

end Factored

theorem eval_factoredE {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ} {ρ : ℕ → ℕ}
    (hc : Ctx G w t x ρ) :
    ((factoredE.eval w x ρ : ℕ) : ZMod (2 ^ w)) = ((Zf G t (ρ vS) : ℤ) : ZMod (2 ^ w)) :=
  Factored.cast_factoredE hc

open Factored Classical in
theorem cost_factoredE : ∃ A d : ℕ, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {w t : ℕ} {x : List ℕ}
    {ρ : ℕ → ℕ}, Ctx G w t x ρ →
      factoredE.cost w x ρ ≤ A * (t + 1) ^ d * (2 ^ (42 * t) + 2 ^ (47 * t + pop (2 * t) (ρ vS))) := by
  obtain ⟨Ka, hKa⟩ := cb_admFailE
  obtain ⟨KL, hKL⟩ := cb_LsumE
  obtain ⟨KR, hKR⟩ := cb_RsumE
  refine ⟨41 + Ka + KL + KR, 1, ?_⟩
  intro n G w t x ρ hc
  set P := Ka * (t + 1) * 1 + 9 with hP
  set B := KL * (t + 1) * (2 ^ (2 * t) * 1) + KR * (t + 1) * (256 ^ t * (2 ^ t * 1)) + 1 with hB
  set M := 256 ^ t * 256 ^ t with hM
  have hbig : M < 2 ^ w := big_lt hc.w_ge
  have hNw : 256 ^ t < 2 ^ w := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hbig
  -- the sum over `g` for fixed `e`
  have hg : ∀ e < 256 ^ t,
      (Ex.sum vg (times (.var vN) (.var vN)) (.sum vh (times (.var vN) (.var vN))
        (.ite admFailE (times LsumE RsumE) (.lit 0)))).cost w x (Function.update ρ ve e) + 6 ≤
      13 + M * (13 + M * P) + ∑ g ∈ Finset.range M, ∑ h ∈ Finset.range M,
        (if Adm (2 * t) (ρ vS) g h then B else 0) := by
    intro e he
    have hc1 := Ctx.upd hc (k := ve) (by decide) (he.trans hNw)
    have := cost_NN hc1 (y := vg) (b := .sum vh (times (.var vN) (.var vN))
        (.ite admFailE (times LsumE RsumE) (.lit 0))) (f := fun g => 13 + M * P +
        ∑ h ∈ Finset.range M, (if Adm (2 * t) (ρ vS) g h then B else 0)) (fun g hgM => by
      have hc2 := Ctx.upd hc1 (k := vg) (by decide) (hgM.trans hbig)
      have := cost_NN hc2 (y := vh) (b := .ite admFailE (times LsumE RsumE) (.lit 0))
        (f := fun h => P + if Adm (2 * t) (ρ vS) g h then B else 0) (fun h hhM => by
          have hc3 := Ctx.upd hc2 (k := vh) (by decide) (hhM.trans hbig)
          have hb := cost_body hKa hKL hKR hc3
          have eS : Function.update (Function.update (Function.update ρ ve e) vg g) vh h vS =
            ρ vS := by simp
          have eg : Function.update (Function.update (Function.update ρ ve e) vg g) vh h vg =
            g := by simp
          have eh : Function.update (Function.update (Function.update ρ ve e) vg g) vh h vh =
            h := by simp
          rw [eS, eg, eh] at hb
          exact hb)
      rw [← hM, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      show _ ≤ 13 + M * P + _
      omega)
    rw [← hM, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, smul_eq_mul, smul_eq_mul] at this
    nlinarith
  have htop : factoredE.cost w x ρ ≤ 5 + 256 ^ t * (13 + M * (13 + M * P) +
      ∑ g ∈ Finset.range M, ∑ h ∈ Finset.range M, (if Adm (2 * t) (ρ vS) g h then B else 0)) := by
    rw [factoredE, Ex.cost.eq_8]
    have e1 : (Ex.var vN).eval w x ρ = 256 ^ t := hc.vN
    have e2 : (Ex.var vN).cost w x ρ = 1 := rfl
    rw [e1, e2]
    have := Finset.sum_le_sum fun e he => hg e (Finset.mem_range.1 he)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  have hQ : ∑ g ∈ Finset.range M, ∑ h ∈ Finset.range M, (if Adm (2 * t) (ρ vS) g h then B else 0) =
      ((Finset.range M ×ˢ Finset.range M).filter fun p => Adm (2 * t) (ρ vS) p.1 p.2).card * B := by
    rw [← Finset.sum_product' (f := fun g h => if Adm (2 * t) (ρ vS) g h then B else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcard := card_adm_le t (ρ vS)
  rw [← hM] at hcard
  set C := ((Finset.range M ×ˢ Finset.range M).filter fun p => Adm (2 * t) (ρ vS) p.1 p.2).card
  set p := pop (2 * t) (ρ vS)
  have hp : p ≤ 2 * t := by
    calc p ≤ (Finset.univ : Finset (Fin (2 * t))).card := Finset.card_filter_le _ _
      _ = 2 * t := by simp
  have hC : C ≤ 2 ^ (30 * t + p) := by
    rw [← pow_add] at hcard
    exact hcard.trans (le_of_eq (by congr 1; omega))
  have ha : (256 : ℕ) ^ t = 2 ^ (8 * t) := pow256_eq t
  have mono : ∀ i j : ℕ, i ≤ j → (2 : ℕ) ^ i ≤ 2 ^ j := fun i j h =>
    Nat.pow_le_pow_right (by norm_num) h
  rw [hQ] at htop
  refine htop.trans (poly_le t (256 ^ t) (2 ^ t) (2 ^ (2 * t)) C _ _ Ka KL KR
    Nat.one_le_two_pow ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [ha]; exact mono _ _ (by omega)
  · simp only [ha, ← pow_add]; exact mono _ _ (by omega)
  · simp only [ha, ← pow_add]; exact mono _ _ (by omega)
  · calc 256 ^ t * C * 2 ^ (2 * t) ≤ 2 ^ (8 * t) * 2 ^ (30 * t + p) * 2 ^ (2 * t) := by
          rw [ha]; gcongr
      _ = 2 ^ (8 * t + (30 * t + p) + 2 * t) := by simp only [← pow_add]
      _ ≤ _ := mono _ _ (by omega)
  · calc 256 ^ t * C * (256 ^ t * 2 ^ t) ≤ 2 ^ (8 * t) * 2 ^ (30 * t + p) * (2 ^ (8 * t) * 2 ^ t) := by
          rw [ha]; gcongr
      _ = 2 ^ (8 * t + (30 * t + p) + (8 * t + t)) := by simp only [← pow_add]
      _ ≤ _ := mono _ _ (by omega)
  · calc 256 ^ t * C ≤ 2 ^ (8 * t) * 2 ^ (30 * t + p) := by rw [ha]; gcongr
      _ = 2 ^ (8 * t + (30 * t + p)) := by simp only [← pow_add]
      _ ≤ _ := mono _ _ (by omega)


end Lax158776Proofs.ProgSem
