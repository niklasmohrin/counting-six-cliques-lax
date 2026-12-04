import Lax158776Proofs.Model

/-!
Correctness and iteration counts of the direct evaluation (Lemma 6).
-/

namespace Lax158776Proofs.Model

open Finset Classical
open Lax158776.SwapDecomposition Lax158776.SwapFactorization Lax158776.SwapSupport

variable {n : ℕ} (G : SimpleGraph (Fin n))

namespace Direct

/-- Digit `i` of `z` in the mixed radix with radices `r`. -/
def mz (r : ℕ → ℕ) (z i : ℕ) : ℕ := z / (∏ j ∈ range i, r j) % r i

/-- Shifting the mixed radix by one position. -/
theorem mz_succ (r : ℕ → ℕ) (z i : ℕ) :
    mz r z (i + 1) = mz (fun j => r (j + 1)) (z / r 0) i := by
  unfold mz
  rw [Finset.prod_range_succ', Nat.div_div_eq_div_mul, Nat.mul_comm (r 0)]

/-- A number below the product of the radices is determined by its digits. -/
theorem mz_inj (ℓ : ℕ) : ∀ (r : ℕ → ℕ) (z z' : ℕ), z < ∏ i ∈ range ℓ, r i →
    z' < ∏ i ∈ range ℓ, r i → (∀ i < ℓ, mz r z i = mz r z' i) → z = z' := by
  induction ℓ with
  | zero => intro r z z' hz hz' _; simp at hz hz'; omega
  | succ ℓ ih =>
    intro r z z' hz hz' h
    rw [Finset.prod_range_succ'] at hz hz'
    have hr : 0 < r 0 := by
      rcases Nat.eq_zero_or_pos (r 0) with h0 | h0
      · rw [h0, mul_zero] at hz; omega
      · exact h0
    have h1 : z / r 0 = z' / r 0 := ih (fun j => r (j + 1)) _ _
      ((Nat.div_lt_iff_lt_mul hr).2 hz) ((Nat.div_lt_iff_lt_mul hr).2 hz')
      (fun i hi => by rw [← mz_succ, ← mz_succ]; exact h (i + 1) (by omega))
    have h0 : z % r 0 = z' % r 0 := by simpa [mz] using h 0 (by omega)
    rw [← Nat.mod_add_div z (r 0), ← Nat.mod_add_div z' (r 0), h0, h1]

/-- The number with given mixed-radix digits. -/
theorem mz_sum (ℓ : ℕ) : ∀ (r e : ℕ → ℕ), (∀ i < ℓ, e i < r i) →
    (∑ i ∈ range ℓ, (∏ j ∈ range i, r j) * e i) < ∏ i ∈ range ℓ, r i ∧
      ∀ i < ℓ, mz r (∑ i ∈ range ℓ, (∏ j ∈ range i, r j) * e i) i = e i := by
  induction ℓ with
  | zero => intro r e _; simp
  | succ ℓ ih =>
    intro r e he
    obtain ⟨h1, h2⟩ := ih (fun j => r (j + 1)) (fun j => e (j + 1))
      (fun i hi => he (i + 1) (by omega))
    have he0 := he 0 (by omega)
    have hr : 0 < r 0 := by omega
    have hsum : (∑ i ∈ range (ℓ + 1), (∏ j ∈ range i, r j) * e i) =
        e 0 + r 0 * ∑ i ∈ range ℓ, (∏ j ∈ range i, r (j + 1)) * e (i + 1) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp only [Finset.prod_range_succ', Finset.prod_range_zero, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Finset.prod_range_succ']
    refine ⟨by nlinarith, fun i hi => ?_⟩
    rcases i with _ | i
    · simp [mz, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he0]
    · rw [mz_succ, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt he0, zero_add]
      exact h2 i (by omega)

/-- Base-256 digits are mixed-radix digits with constant radix. -/
theorem dig_eq_mz (x i : ℕ) : dig x i = mz (fun _ => 256) x i := by simp [dig, mz]

/-- A number below `256 ^ ℓ` is determined by its first `ℓ` digits. -/
theorem eq_of_dig (ℓ x y : ℕ) (hx : x < 256 ^ ℓ) (hy : y < 256 ^ ℓ)
    (h : ∀ i < ℓ, dig x i = dig y i) : x = y :=
  mz_inj ℓ (fun _ => 256) x y (by simpa using hx) (by simpa using hy)
    (fun i hi => by rw [← dig_eq_mz, ← dig_eq_mz]; exact h i hi)

/-- The number with base-256 digits `e`. -/
theorem num_spec (ℓ : ℕ) (e : ℕ → ℕ) (he : ∀ i < ℓ, e i < 256) :
    (∑ i ∈ range ℓ, 256 ^ i * e i) < 256 ^ ℓ ∧
      ∀ i < ℓ, dig (∑ i ∈ range ℓ, 256 ^ i * e i) i = e i := by
  have := mz_sum ℓ (fun _ => 256) e he
  simpa [dig_eq_mz] using this


/-- The condition on `(w_i, s'_i) = (x, y)` for the factor of `K_S` at `i` to be nonzero. -/
def Loc (S s w' i x y : ℕ) : Prop :=
  if S.testBit i then dig s i = dig w' i ∧ x = y
  else if dig s i = dig w' i then x = y ∧ x ≠ dig s i else x = dig w' i ∧ y = dig s i

/-- The factors of `K_S` are nonzero exactly under `Loc`. -/
theorem KN_ne_zero (ℓ S s w s' w' : ℕ) :
    KN ℓ S s w s' w' ≠ 0 ↔ ∀ i < ℓ, Loc S s w' i (dig w i) (dig s' i) := by
  unfold KN Loc
  rw [Finset.prod_ne_zero_iff]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_range]
  refine imp_congr_right fun _ => ?_
  cases S.testBit i <;> simp only [iv] <;> split_ifs <;> omega

/-- A nonzero `K_S` forces agreement on `S`. -/
theorem agree_of_KN (ℓ S s w s' w' : ℕ) (h : KN ℓ S s w s' w' ≠ 0) : Agree ℓ S s w' := by
  intro i hi hS
  have := (KN_ne_zero ℓ S s w s' w').1 h i hi
  simp only [Loc, hS, if_true] at this
  exact this.1

/-- Every radix is positive. -/
theorem radix_pos (S s w' i : ℕ) : 0 < radix S s w' i := by
  unfold radix; split_ifs <;> norm_num

/-- A mixed-radix digit is below its radix. -/
theorem zdig_lt (S s w' z i : ℕ) : zdig S s w' z i < radix S s w' i :=
  Nat.mod_lt _ (radix_pos S s w' i)

/-- A base-256 digit is below 256. -/
theorem dig_lt (x i : ℕ) : dig x i < 256 := Nat.mod_lt _ (by norm_num)

/-- The enumerated digits are digits, and satisfy `Loc` under agreement. -/
theorem decDigit_spec (S s w' z i : ℕ) (hA : S.testBit i = true → dig s i = dig w' i) :
    (decDigit S s w' z i).1 < 256 ∧ (decDigit S s w' z i).2 < 256 ∧
      Loc S s w' i (decDigit S s w' z i).1 (decDigit S s w' z i).2 := by
  have h1 := zdig_lt S s w' z i
  have h2 := dig_lt s i
  have h3 := dig_lt w' i
  unfold decDigit Loc
  unfold radix at h1
  split_ifs at h1 ⊢ <;> simp_all <;> omega

/-- The enumerated digits determine the mixed-radix digit. -/
theorem zdig_eq_of_decDigit (S s w' z z' i : ℕ)
    (h : decDigit S s w' z i = decDigit S s w' z' i) : zdig S s w' z i = zdig S s w' z' i := by
  have h1 := zdig_lt S s w' z i
  have h2 := zdig_lt S s w' z' i
  unfold decDigit at h
  unfold radix at h1 h2
  split_ifs at h h1 h2 <;> simp_all [Prod.ext_iff] <;> omega

/-- The pair enumerated by `z`: bounds and digits. -/
theorem dec_spec (ℓ S s w' z : ℕ) (hA : Agree ℓ S s w') :
    (dec ℓ S s w' z).1 < 256 ^ ℓ ∧ (dec ℓ S s w' z).2 < 256 ^ ℓ ∧
      ∀ i < ℓ, dig (dec ℓ S s w' z).1 i = (decDigit S s w' z i).1 ∧
        dig (dec ℓ S s w' z).2 i = (decDigit S s w' z i).2 := by
  have h1 := num_spec ℓ (fun i => (decDigit S s w' z i).1)
    fun i hi => (decDigit_spec S s w' z i (hA i hi)).1
  have h2 := num_spec ℓ (fun i => (decDigit S s w' z i).2)
    fun i hi => (decDigit_spec S s w' z i (hA i hi)).2.1
  exact ⟨h1.1, h2.1, fun i hi => ⟨h1.2 i hi, h2.2 i hi⟩⟩

/-- Every enumerated pair is in the support. -/
theorem KN_dec_ne_zero (ℓ S s w' z : ℕ) (hA : Agree ℓ S s w') :
    KN ℓ S s (dec ℓ S s w' z).1 (dec ℓ S s w' z).2 w' ≠ 0 := by
  rw [KN_ne_zero]
  intro i hi
  obtain ⟨_, _, h⟩ := dec_spec ℓ S s w' z hA
  rw [(h i hi).1, (h i hi).2]
  exact (decDigit_spec S s w' z i (hA i hi)).2.2

/-- The enumeration is injective. -/
theorem dec_injOn (ℓ S s w' : ℕ) (hA : Agree ℓ S s w') :
    Set.InjOn (dec ℓ S s w') (range (radixProd ℓ S s w')) := by
  intro z hz z' hz' h
  simp only [coe_range, Set.mem_Iio] at hz hz'
  obtain ⟨_, _, hd⟩ := dec_spec ℓ S s w' z hA
  obtain ⟨_, _, hd'⟩ := dec_spec ℓ S s w' z' hA
  refine mz_inj ℓ (radix S s w') z z' hz hz' fun i hi => zdig_eq_of_decDigit S s w' z z' i ?_
  rw [Prod.ext_iff, ← (hd i hi).1, ← (hd i hi).2, ← (hd' i hi).1, ← (hd' i hi).2, h]
  exact ⟨rfl, rfl⟩

/-- Every pair in the support is enumerated. -/
theorem dec_surj (ℓ S s w' : ℕ) (p : ℕ × ℕ) (h1 : p.1 < 256 ^ ℓ) (h2 : p.2 < 256 ^ ℓ)
    (hK : KN ℓ S s p.1 p.2 w' ≠ 0) : ∃ z < radixProd ℓ S s w', dec ℓ S s w' z = p := by
  have hA := agree_of_KN ℓ S s p.1 p.2 w' hK
  have hL := (KN_ne_zero ℓ S s p.1 p.2 w').1 hK
  let e : ℕ → ℕ := fun i => if S.testBit i then dig p.1 i else if dig s i = dig w' i then
    (if dig p.1 i < dig s i then dig p.1 i else dig p.1 i - 1) else 0
  have he : ∀ i < ℓ, e i < radix S s w' i := by
    intro i hi
    have hLi := hL i hi
    have hd1 := dig_lt p.1 i
    have hd2 := dig_lt s i
    simp only [e, radix]
    simp only [Loc] at hLi
    split_ifs at hLi ⊢ <;> omega
  obtain ⟨hz, hd⟩ := mz_sum ℓ (radix S s w') e he
  refine ⟨_, hz, ?_⟩
  obtain ⟨b1, b2, hdd⟩ := dec_spec ℓ S s w' (∑ i ∈ range ℓ, (∏ j ∈ range i, radix S s w' j) * e i) hA
  have key : ∀ i < ℓ, (decDigit S s w' (∑ i ∈ range ℓ, (∏ j ∈ range i, radix S s w' j) * e i) i)
      = (dig p.1 i, dig p.2 i) := by
    intro i hi
    have hz' : zdig S s w' (∑ i ∈ range ℓ, (∏ j ∈ range i, radix S s w' j) * e i) i = e i :=
      hd i hi
    have hLi := hL i hi
    unfold decDigit
    rw [hz']
    simp only [e]
    simp only [Loc] at hLi
    split_ifs at hLi ⊢ <;> simp only [Prod.ext_iff, true_and] <;> omega
  refine Prod.ext (eq_of_dig ℓ _ _ b1 h1 fun i hi => ?_) (eq_of_dig ℓ _ _ b2 h2 fun i hi => ?_)
  · rw [(hdd i hi).1, key i hi]
  · rw [(hdd i hi).2, key i hi]


/-- The swap term of the strings of numbers is `KN`. -/
theorem swapTerm_str (ℓ S s w s' w' : ℕ) :
    swapTerm (setOf ℓ S) (str ℓ s) (str ℓ w) (str ℓ s') (str ℓ w') = KN ℓ S s w s' w' := by
  unfold swapTerm KN setOf
  rw [Finset.prod_range (fun i => if S.testBit i = true then
      iv (dig s i = dig w' i ∧ dig w i = dig s' i) else
      iv (dig s i = dig s' i ∧ dig w i = dig w' i) - iv (dig s i = dig w' i ∧ dig w i = dig s' i)),
    Finset.prod_ite, Finset.compl_filter]
  simp [str, Fin.ext_iff]

/-- Sum over pairs `(c, d)` of numbers below `N` as a sum over `c + N d < N ^ 2`. -/
theorem sum_pair (N : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ c ∈ range N, ∑ d ∈ range N, F c d = ∑ w ∈ range (N * N), F (w % N) (w / N) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => p.1 + N * p.2) (fun w => (w % N, w / N)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_range] at hp ⊢
    nlinarith
  · intro w hw
    simp only [mem_product, mem_range] at hw ⊢
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hw
      · exact h
    exact ⟨Nat.mod_lt _ hN, (Nat.div_lt_iff_lt_mul hN).2 hw⟩
  · intro p hp
    simp only [mem_product, mem_range] at hp
    have hN : 0 < N := by omega
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · simp [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hp.1]
  · intro w _
    exact Nat.mod_add_div w N
  · intro p hp
    simp only [mem_product, mem_range] at hp
    have hN : 0 < N := by omega
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.add_mul_div_left _ _ hN,
      Nat.div_eq_of_lt hp.1]

/-- Reordering eight nested sums as in equation (3). -/
theorem reorder (R : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ c ∈ R, ∑ d ∈ R, ∑ e ∈ R, ∑ f ∈ R, ∑ a' ∈ R, ∑ b' ∈ R, ∑ c' ∈ R, ∑ d' ∈ R,
        F c d e f a' b' c' d' =
      ∑ c' ∈ R, ∑ d' ∈ R, ∑ f ∈ R, ∑ c ∈ R, ∑ d ∈ R, ∑ a' ∈ R, ∑ b' ∈ R, ∑ e ∈ R,
        F c d e f a' b' c' d' := by
  simp only [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, x.2.2.2.1, x.1, x.2.1,
      x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.1))
    (fun y => (y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.2.2, y.2.2.1, y.2.2.2.2.2.1,
      y.2.2.2.2.2.2.1, y.1, y.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_product] at hx ⊢; tauto
  · intro x hx; simp only [mem_product] at hx ⊢; tauto
  · intro x _; rfl
  · intro x _; rfl
  · intro x _; rfl

/-- The enumeration of the support computes the sum over all pairs `(w, s')`. -/
theorem sum_dec (ℓ S s w' : ℕ) (H : ℕ × ℕ → ℤ) :
    (if Agree ℓ S s w' then ∑ z ∈ range (radixProd ℓ S s w'),
        KN ℓ S s (dec ℓ S s w' z).1 (dec ℓ S s w' z).2 w' * H (dec ℓ S s w' z) else 0) =
      ∑ p ∈ range (256 ^ ℓ) ×ˢ range (256 ^ ℓ), KN ℓ S s p.1 p.2 w' * H p := by
  split_ifs with hA
  · rw [← Finset.sum_image (f := fun p => KN ℓ S s p.1 p.2 w' * H p) (dec_injOn ℓ S s w' hA)]
    apply Finset.sum_subset
    · intro p hp
      obtain ⟨z, _, rfl⟩ := mem_image.1 hp
      obtain ⟨b1, b2, _⟩ := dec_spec ℓ S s w' z hA
      simp only [mem_product, mem_range]
      exact ⟨b1, b2⟩
    · intro p hp hpn
      by_contra hne
      simp only [mem_product, mem_range] at hp
      obtain ⟨z, hz, hzp⟩ := dec_surj ℓ S s w' p hp.1 hp.2 (left_ne_zero_of_mul hne)
      exact hpn (mem_image.2 ⟨z, mem_range.2 hz, hzp⟩)
  · symm
    refine Finset.sum_eq_zero fun p _ => ?_
    by_contra hne
    exact hA (agree_of_KN ℓ S s p.1 p.2 w' (left_ne_zero_of_mul hne))


/-- Numbers below `256 ^ ℓ` are determined by their strings. -/
theorem str_injOn (ℓ : ℕ) : Set.InjOn (fun p : ℕ × ℕ => (str ℓ p.1, str ℓ p.2))
    ↑(range (256 ^ ℓ) ×ˢ range (256 ^ ℓ)) := by
  intro p hp p' hp' h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  simp only [Prod.mk.injEq] at h
  refine Prod.ext (eq_of_dig ℓ _ _ hp.1 hp'.1 fun i hi => ?_)
    (eq_of_dig ℓ _ _ hp.2 hp'.2 fun i hi => ?_)
  · have := congrFun h.1 ⟨i, hi⟩
    simp only [str] at this
    exact congrArg Fin.val this
  · have := congrFun h.2 ⟨i, hi⟩
    simp only [str] at this
    exact congrArg Fin.val this

/-- Under agreement, the enumeration has at most as many elements as the support
(in fact exactly as many). -/
theorem radixProd_le_card (ℓ S s w' : ℕ) (hA : Agree ℓ S s w') :
    radixProd ℓ S s w' ≤ (support (setOf ℓ S) (str ℓ s) (str ℓ w')).card := by
  have h := Finset.card_le_card_of_injOn
    (fun z => (str ℓ (dec ℓ S s w' z).1, str ℓ (dec ℓ S s w' z).2))
    (s := range (radixProd ℓ S s w')) (t := support (setOf ℓ S) (str ℓ s) (str ℓ w')) ?_ ?_
  · simpa using h
  · intro z _
    simp only [support, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, swapTerm_str]
    exact KN_dec_ne_zero ℓ S s w' z hA
  · intro z hz z' hz' h
    obtain ⟨b1, b2, _⟩ := dec_spec ℓ S s w' z hA
    obtain ⟨b1', b2', _⟩ := dec_spec ℓ S s w' z' hA
    exact dec_injOn ℓ S s w' hA hz hz' (str_injOn ℓ (by simp [b1, b2]) (by simp [b1', b2']) h)

/-- The enumeration is nonempty. -/
theorem radixProd_pos (ℓ S s w' : ℕ) : 0 < radixProd ℓ S s w' :=
  Finset.prod_pos fun i _ => radix_pos S s w' i

/-- `256 ^ t * 256 ^ t = 256 ^ (2 t)`. -/
theorem sq_pow (t : ℕ) : 256 ^ t * 256 ^ t = 256 ^ (2 * t) := by rw [← pow_add, two_mul]

end Direct

open Direct

theorem Zd_eq (t S : ℕ) (_hS : S < 2 ^ (2 * t)) : Zd G t S = ZS G t (setOf (2 * t) S) := by
  have hinner : ∀ a b c' d' f, (if Agree (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') then
      first G t S a b c' d' f else 0) =
      ∑ c ∈ range (256 ^ t), ∑ d ∈ range (256 ^ t), ∑ a' ∈ range (256 ^ t),
        ∑ b' ∈ range (256 ^ t),
          KN (2 * t) S (a + 256 ^ t * b) (c + 256 ^ t * d) (a' + 256 ^ t * b')
            (c' + 256 ^ t * d') * C4 G a b c d * A G a' f * A G b' f := by
    intro a b c' d' f
    rw [sum_pair]
    simp_rw [sum_pair (256 ^ t), Nat.mod_add_div, sq_pow, ← Finset.sum_product']
    refine Eq.trans ?_ ((sum_dec (2 * t) S _ _ (fun p => C4 G a b (p.1 % 256 ^ t)
      (p.1 / 256 ^ t) * A G (p.2 % 256 ^ t) f * A G (p.2 / 256 ^ t) f)).trans
      (Finset.sum_congr rfl fun p _ => by ring))
    unfold first
    split_ifs
    · exact Finset.sum_congr rfl fun z _ => by ring
    · rfl
  have hmul : ∀ a b c' d' f, (if Agree (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') then
      first G t S a b c' d' f * second G t a b c' d' f else 0) =
      (if Agree (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') then
      first G t S a b c' d' f else 0) * second G t a b c' d' f := by
    intro a b c' d' f
    split_ifs <;> simp
  have hT : ∀ a b c d e f a' b' c' d' (k : ℤ), U G a b c d e * k * P G a' b' c' d' e f =
      k * C4 G a b c d * A G a' f * A G b' f *
        (A G a e * A G b e * A G c' e * A G d' e * A G c' f * A G d' f * A G e f) := by
    intros; unfold U P C4; ring
  unfold Zd ZS
  simp_rw [hmul, hinner]
  unfold second
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [swapTerm_str]
  simp only [hT]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact (reorder _ _).symm

/-- At most `256 ^ (2ℓ - |S|)` pairs `(s, w')` agree on `S` (Lemma 4, first bound). -/
theorem card_agree_le (t S : ℕ) :
    ((range (256 ^ t * 256 ^ t) ×ˢ range (256 ^ t * 256 ^ t)).filter
        fun p => Agree (2 * t) S p.1 p.2).card ≤ 256 ^ (2 * (2 * t) - pop (2 * t) S) := by
  rw [sq_pow]
  refine le_trans ?_ (Lax158776.SwapSupport.card_support_nonempty_le (q := 256) (setOf (2 * t) S))
  refine Finset.card_le_card_of_injOn (fun p => (str (2 * t) p.1, str (2 * t) p.2)) ?_
    ((str_injOn (2 * t)).mono (Finset.coe_subset.2 (filter_subset _ _)))
  intro p hp
  simp only [coe_filter, Set.mem_ofPred_eq] at hp
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact Finset.card_pos.1 ((radixProd_pos _ _ _ _).trans_le (radixProd_le_card _ _ _ _ hp.2))

/-- The enumerations of the direct evaluation have total length at most
`256 ^ (2ℓ) * 2 ^ (ℓ - |S|)` (Lemma 4, second bound). -/
theorem sum_radixProd_le (t S : ℕ) :
    ∑ p ∈ (range (256 ^ t * 256 ^ t) ×ˢ range (256 ^ t * 256 ^ t)).filter
        (fun p => Agree (2 * t) S p.1 p.2), radixProd (2 * t) S p.1 p.2 ≤
      256 ^ (2 * (2 * t)) * 2 ^ (2 * t - pop (2 * t) S) := by
  rw [sq_pow]
  set F := (range (256 ^ (2 * t)) ×ˢ range (256 ^ (2 * t))).filter
    (fun p => Agree (2 * t) S p.1 p.2)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (str (2 * t) p.1, str (2 * t) p.2)) ↑F :=
    (str_injOn (2 * t)).mono (Finset.coe_subset.2 (filter_subset _ _))
  calc ∑ p ∈ F, radixProd (2 * t) S p.1 p.2
      ≤ ∑ p ∈ F, (support (setOf (2 * t) S) (str (2 * t) p.1) (str (2 * t) p.2)).card :=
        Finset.sum_le_sum fun p hp => radixProd_le_card _ _ _ _ (mem_filter.1 hp).2
    _ = ∑ q ∈ F.image (fun p : ℕ × ℕ => (str (2 * t) p.1, str (2 * t) p.2)),
          (support (setOf (2 * t) S) q.1 q.2).card := by
            rw [Finset.sum_image hinj]
    _ ≤ ∑ q : (Fin (2 * t) → Fin 256) × (Fin (2 * t) → Fin 256),
          (support (setOf (2 * t) S) q.1 q.2).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ s : Fin (2 * t) → Fin 256, ∑ w' : Fin (2 * t) → Fin 256,
          (support (setOf (2 * t) S) s w').card := Fintype.sum_prod_type _
    _ ≤ _ := Lax158776.SwapSupport.sum_card_support_le (setOf (2 * t) S)

end Lax158776Proofs.Model
