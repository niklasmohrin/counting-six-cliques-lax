import Lax158776Proofs.Model

/-!
Correctness and iteration count of the factored evaluation (Lemma 5).
-/

namespace Lax158776Proofs.Model

open Finset Classical
open Lax158776.SwapDecomposition Lax158776.SwapFactorization Lax158776.SwapSupport

variable {n : ℕ} (G : SimpleGraph (Fin n))

namespace Factored

/-- Digits of a sum `∑ b^i d_i` with digits `d_i < b`. -/
theorem digSum (b : ℕ) (hb : 0 < b) : ∀ (m : ℕ) (d : ℕ → ℕ), (∀ i, d i < b) → ∀ j,
    (∑ i ∈ range m, b ^ i * d i) / b ^ j % b = if j < m then d j else 0 := by
  intro m
  induction m with
  | zero => intro d _ j; simp
  | succ m ih =>
    intro d hd j
    rw [sum_range_succ']
    have hs : ∑ i ∈ range m, b ^ (i + 1) * d (i + 1) = b * ∑ i ∈ range m, b ^ i * d (i + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [hs]
    rcases j with _ | j
    · simp [Nat.mod_eq_of_lt (hd 0)]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, one_mul, add_comm,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hd 0), zero_add,
        ih (fun i => d (i + 1)) (fun i => hd _) j]
      simp

/-- Bound of a sum `∑ b^i d_i` with digits `d_i < b`. -/
theorem digSum_lt (b : ℕ) (hb : 0 < b) : ∀ (m : ℕ) (d : ℕ → ℕ), (∀ i, d i < b) →
    ∑ i ∈ range m, b ^ i * d i < b ^ m := by
  intro m
  induction m with
  | zero => intro d _; simp
  | succ m ih =>
    intro d hd
    rw [sum_range_succ]
    have := ih d hd
    have h2 : b ^ m * d m ≤ b ^ m * (b - 1) := Nat.mul_le_mul_left _ (by have := hd m; omega)
    have h3 : b ^ m * (b - 1) + b ^ m = b ^ (m + 1) := by
      rw [pow_succ]; cases b with
      | zero => omega
      | succ b => simp; ring
    omega

/-- A number below `b^m` is the sum of its digits. -/
theorem sum_digits (b : ℕ) (hb : 0 < b) : ∀ (m x : ℕ), x < b ^ m →
    ∑ i ∈ range m, b ^ i * (x / b ^ i % b) = x := by
  intro m
  induction m with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ m ih =>
    intro x hx
    rw [sum_range_succ']
    have hs : ∑ i ∈ range m, b ^ (i + 1) * (x / b ^ (i + 1) % b) =
        b * ∑ i ∈ range m, b ^ i * (x / b / b ^ i % b) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; ring
    rw [hs, ih (x / b) (by rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]; exact hx)]
    simp [Nat.div_add_mod]

theorem dig_lt (x i : ℕ) : dig x i < 256 := Nat.mod_lt _ (by norm_num)

/-- Numbers below `256^m` with equal digits are equal. -/
theorem eq_of_dig (m x y : ℕ) (hx : x < 256 ^ m) (hy : y < 256 ^ m)
    (h : ∀ i < m, dig x i = dig y i) : x = y := by
  rw [← sum_digits 256 (by norm_num) m x hx, ← sum_digits 256 (by norm_num) m y hy]
  exact sum_congr rfl fun i hi => by rw [← dig, ← dig, h i (mem_range.1 hi)]

theorem dig_sum (m : ℕ) (d : ℕ → ℕ) (hd : ∀ i, d i < 256) (j : ℕ) (hj : j < m) :
    dig (∑ i ∈ range m, 256 ^ i * d i) j = d j := by
  rw [dig, digSum 256 (by norm_num) m d hd j, if_pos hj]

theorem testBit_sum (m : ℕ) (c : ℕ → Prop) [DecidablePred c] (j : ℕ) :
    (∑ i ∈ range m, 2 ^ i * (if c i then 1 else 0)).testBit j = decide (j < m ∧ c j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, digSum 2 (by norm_num) m _ (fun i => by split_ifs <;> norm_num)]
  by_cases hj : j < m <;> by_cases hc : c j <;> simp [hj, hc]

theorem land_eq_zero {σ S : ℕ} : Nat.land σ S = 0 ↔ ∀ i, ¬ (σ.testBit i = true ∧ S.testBit i = true) := by
  change (σ &&& S) = 0 ↔ _
  constructor
  · intro h i hi
    have := Nat.testBit_land σ S i
    rw [h, Nat.zero_testBit, hi.1, hi.2] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.zero_testBit]
    by_cases h1 : σ.testBit i = true
    · have h2 : S.testBit i = false := by simpa [h1] using h i
      simp [h1, h2]
    · simp [h1]

/-- The generic swap weight with forced pair `(p_i, q_i)` at `i ∈ S`. -/
def W (m S : ℕ) (p q : ℕ → ℕ) (x y : ℕ) : ℤ :=
  ∏ i ∈ range m, if S.testBit i then iv (dig x i = p i ∧ dig y i = q i)
    else antiN (p i) (q i) (dig x i) (dig y i)

theorem W_ne_zero {m S : ℕ} {p q : ℕ → ℕ} {x y : ℕ} (h : W m S p q x y ≠ 0) (i : ℕ) (hi : i < m) :
    (S.testBit i = true → dig x i = p i ∧ dig y i = q i) ∧
    (S.testBit i = false → (dig x i = p i ∧ dig y i = q i) ∨ (dig x i = q i ∧ dig y i = p i)) := by
  have := Finset.prod_ne_zero_iff.1 h i (mem_range.2 hi)
  constructor
  · intro hS
    rw [if_pos hS, iv] at this
    by_contra hc; exact this (if_neg hc)
  · intro hS
    rw [if_neg (by simp [hS]), antiN] at this
    split_ifs at this with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd rfl this

/-- Enumeration of the support of `W` by the swapped indices. -/
theorem enum (m S : ℕ) (p q : ℕ → ℕ) (hpq : ∀ i < m, S.testBit i = false → p i ≠ q i)
    (X Y : ℕ → ℕ)
    (hX : ∀ σ < 2 ^ m, Nat.land σ S = 0 → X σ < 256 ^ m ∧
      ∀ i < m, dig (X σ) i = if σ.testBit i then q i else p i)
    (hY : ∀ σ < 2 ^ m, Nat.land σ S = 0 → Y σ < 256 ^ m ∧
      ∀ i < m, dig (Y σ) i = if σ.testBit i then p i else q i)
    (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ range (256 ^ m), ∑ y ∈ range (256 ^ m), F x y * W m S p q x y =
      ∑ σ ∈ range (2 ^ m),
        if Nat.land σ S = 0 then F (X σ) (Y σ) * W m S p q (X σ) (Y σ) else 0 := by
  rw [← Finset.sum_product' (f := fun x y => F x y * W m S p q x y)]
  symm
  have hland : ∀ σ ∈ range (2 ^ m), (if Nat.land σ S = 0 then F (X σ) (Y σ) * W m S p q (X σ) (Y σ)
      else 0) ≠ 0 → Nat.land σ S = 0 := by
    intro σ _ h; by_contra hc; exact h (if_neg hc)
  apply Finset.sum_bij_ne_zero (fun σ _ _ => (X σ, Y σ))
  · intro σ h1 h2
    have hl := hland σ h1 h2
    have h1' := mem_range.1 h1
    simp only [mem_product, mem_range]
    exact ⟨(hX σ h1' hl).1, (hY σ h1' hl).1⟩
  · intro σ₁ h11 h12 σ₂ h21 h22 heq
    have hl1 := hland _ h11 h12
    have hl2 := hland _ h21 h22
    have h11' := mem_range.1 h11
    have h21' := mem_range.1 h21
    have hx : X σ₁ = X σ₂ := congrArg Prod.fst heq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · by_cases hS : S.testBit i = true
      · have a1 := (land_eq_zero.1 hl1) i
        have a2 := (land_eq_zero.1 hl2) i
        rw [hS] at a1 a2
        cases hb1 : σ₁.testBit i <;> cases hb2 : σ₂.testBit i <;> simp_all
      · have hne := hpq i hi (by simpa using hS)
        have d1 := (hX σ₁ h11' hl1).2 i hi
        have d2 := (hX σ₂ h21' hl2).2 i hi
        rw [hx, d2] at d1
        cases hb1 : σ₁.testBit i <;> cases hb2 : σ₂.testBit i <;> rw [hb1, hb2] at d1 <;>
          simp only [Bool.false_eq_true, if_false, if_true] at d1
        · exact absurd d1.symm hne
        · exact absurd d1 hne
    · push Not at hi
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h11' (Nat.pow_le_pow_right (by norm_num) hi)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h21' (Nat.pow_le_pow_right (by norm_num) hi))]
  · rintro ⟨x, y⟩ hxy hne
    simp only [mem_product, mem_range] at hxy
    have hW : W m S p q x y ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨σ, hbit, hσlt⟩ : ∃ σ : ℕ, (∀ j, σ.testBit j = decide (j < m ∧ dig x j ≠ p j)) ∧
        σ < 2 ^ m :=
      ⟨_, testBit_sum m (fun i => dig x i ≠ p i),
        digSum_lt 2 (by norm_num) m _ (fun i => by split_ifs <;> norm_num)⟩
    have hl : Nat.land σ S = 0 := by
      rw [land_eq_zero]
      rintro j ⟨h1, h2⟩
      rw [hbit] at h1
      simp only [decide_eq_true_eq] at h1
      exact h1.2 ((W_ne_zero hW j h1.1).1 h2).1
    have hXσ : X σ = x := by
      refine eq_of_dig m _ _ (hX σ hσlt hl).1 hxy.1 fun i hi => ?_
      rw [(hX σ hσlt hl).2 i hi, hbit]
      have hw := W_ne_zero hW i hi
      by_cases hc : dig x i = p i
      · simp [hc]
      · have hS : S.testBit i = false := by
          by_contra h; exact hc (hw.1 (by simpa using h)).1
        have := hw.2 hS
        simp [hc, hi]
        tauto
    have hYσ : Y σ = y := by
      refine eq_of_dig m _ _ (hY σ hσlt hl).1 hxy.2 fun i hi => ?_
      rw [(hY σ hσlt hl).2 i hi, hbit]
      have hw := W_ne_zero hW i hi
      by_cases hS : S.testBit i = true
      · have := hw.1 hS
        simp [this.1, this.2]
      · have hS' : S.testBit i = false := by simpa using hS
        have hne := hpq i hi hS'
        have := hw.2 hS'
        by_cases hc : dig x i = p i
        · simp [hc]
          rcases this with h | h
          · exact h.2.symm
          · exact absurd (hc.symm.trans h.1) hne
        · simp [hc, hi]
          rcases this with h | h
          · exact absurd h.1 hc
          · exact h.2.symm
    refine ⟨σ, mem_range.2 hσlt, ?_, ?_⟩
    · rw [if_pos hl, hXσ, hYσ]; exact hne
    · rw [hXσ, hYσ]
  · intro σ h1 h2
    rw [if_pos (hland σ h1 h2)]

theorem pick_lt (σ g h i : ℕ) : pick σ g h i < 256 := by
  unfold pick; split_ifs <;> exact dig_lt _ _

theorem mix_lt (m σ g h : ℕ) : mix m σ g h < 256 ^ m :=
  digSum_lt 256 (by norm_num) m _ (pick_lt σ g h)

theorem dig_mix (m σ g h i : ℕ) (hi : i < m) : dig (mix m σ g h) i = pick σ g h i :=
  dig_sum m _ (pick_lt σ g h) i hi

/-- Strings of length `ℓ` correspond to numbers below `256^ℓ`. -/
theorem sum_strings (ℓ : ℕ) (φ : (Fin ℓ → Fin 256) → ℤ) :
    ∑ s : Fin ℓ → Fin 256, φ s = ∑ g ∈ range (256 ^ ℓ), φ (str ℓ g) := by
  have hd : ∀ (s : Fin ℓ → Fin 256) i, (if h : i < ℓ then ((s ⟨i, h⟩ : Fin 256) : ℕ) else 0) < 256 := by
    intro s i; split_ifs <;> simp
  symm
  apply sum_nbij' (str ℓ) (fun s => ∑ i ∈ range ℓ, 256 ^ i * (if h : i < ℓ then (s ⟨i, h⟩ : ℕ) else 0))
  · intro a _; exact mem_univ _
  · intro s _; exact mem_range.2 (digSum_lt 256 (by norm_num) ℓ _ (hd s))
  · intro g hg
    conv_rhs => rw [← sum_digits 256 (by norm_num) ℓ g (mem_range.1 hg)]
    refine sum_congr rfl fun i hi => ?_
    rw [dif_pos (mem_range.1 hi)]; rfl
  · intro s _
    funext i
    apply Fin.ext
    change dig _ i = _
    rw [dig_sum ℓ _ (hd s) i i.2, dif_pos i.2]
  · intro _ _; rfl

/-- The swap term on the strings of numbers, factored over numbers `g, h` (Lemma 3). -/
theorem swap_num (ℓ S x y x' y' : ℕ) :
    swapTerm (setOf ℓ S) (str ℓ x) (str ℓ y) (str ℓ x') (str ℓ y') =
      ∑ g ∈ range (256 ^ ℓ), ∑ h ∈ range (256 ^ ℓ),
        if Adm ℓ S g h then wtL ℓ S g h x y * wtR ℓ S g h x' y' else 0 := by
  rw [swapTerm_eq_sum, sum_strings]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_strings]
  refine sum_congr rfl fun h _ => ?_
  have hc : (∀ i ∉ setOf ℓ S, str ℓ g i < str ℓ h i) ↔ Adm ℓ S g h := by
    simp only [setOf, mem_filter, mem_univ, true_and, Adm, Fin.lt_def, str]
    constructor
    · intro H i hi hS; exact H ⟨i, hi⟩ (by simp [hS])
    · intro H i hS; exact H i i.2 (by simpa using hS)
  have key : ∀ A B : ℕ → ℤ, (∏ i ∈ setOf ℓ S, A i) * ∏ i ∈ (setOf ℓ S)ᶜ, B i =
      ∏ i ∈ range ℓ, if S.testBit i then A i else B i := by
    intro A B
    rw [← Fin.prod_univ_eq_prod_range (fun i => if S.testBit i then A i else B i), prod_ite,
      setOf, compl_filter]
  have e1 : ∀ (i : Fin ℓ) (u v a b : ℕ), iv (str ℓ u i = str ℓ a i ∧ str ℓ v i = str ℓ b i) =
      iv (dig u i = dig a i ∧ dig v i = dig b i) := by
    intro i u v a b; simp [iv, str, Fin.ext_iff]
  have e2 : ∀ (i : Fin ℓ) (u v a b : ℕ), antiComm (str ℓ a i) (str ℓ b i) (str ℓ u i) (str ℓ v i) =
      antiN (dig a i) (dig b i) (dig u i) (dig v i) := by
    intro i u v a b; simp [antiComm, antiN, str, Fin.ext_iff]
  by_cases hA : Adm ℓ S g h
  · rw [if_pos hA, if_pos (hc.2 hA), wtL, wtR, ← key, ← key]
    simp only [e1, e2]
  · rw [if_neg hA, if_neg (mt hc.1 hA)]

/-- Reindexing a pair `a, b < N` by `a + N b`. -/
theorem sum_pair (N : ℕ) (hN : 0 < N) (F : ℕ → ℕ → ℤ) :
    ∑ a ∈ range N, ∑ b ∈ range N, F a b = ∑ x ∈ range (N * N), F (x % N) (x / N) := by
  rw [← sum_product' (f := F)]
  have hinv : ∀ p ∈ range N ×ˢ range N, ((p.1 + N * p.2) % N, (p.1 + N * p.2) / N) = p := by
    rintro ⟨a, b⟩ hp
    simp only [mem_product, mem_range] at hp
    simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hN, Nat.mod_eq_of_lt hp.1,
      Nat.div_eq_of_lt hp.1]
  apply sum_nbij' (fun p => p.1 + N * p.2) (fun x => (x % N, x / N))
  · rintro ⟨a, b⟩ hp
    simp only [mem_product, mem_range] at hp ⊢
    nlinarith
  · intro x hx
    simp only [mem_product, mem_range] at hx ⊢
    exact ⟨Nat.mod_lt _ hN, Nat.div_lt_of_lt_mul hx⟩
  · exact hinv
  · intro x _; exact Nat.mod_add_div x N
  · intro p hp
    have := Prod.ext_iff.1 (hinv p hp)
    simp only at this
    rw [this.1, this.2]

theorem dig_low (t a b i : ℕ) (ha : a < 256 ^ t) (hi : i < t) :
    dig (a + 256 ^ t * b) i = dig a i := by
  obtain ⟨k, rfl⟩ : ∃ k, t = i + 1 + k := ⟨t - i - 1, by omega⟩
  have : 256 ^ (i + 1 + k) * b = 256 ^ i * (256 * (256 ^ k * b)) := by ring
  rw [dig, dig, this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem dig_high (t a b i : ℕ) (ha : a < 256 ^ t) :
    dig (a + 256 ^ t * b) (t + i) = dig b i := by
  rw [dig, dig, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha, zero_add]

theorem dig_div (t g i : ℕ) : dig (g / 256 ^ t) i = dig g (t + i) := by
  rw [dig, dig, Nat.div_div_eq_div_mul, ← pow_add]

/-- `wtR` over `2t` digits splits into the lower and the upper `t` digits. -/
theorem wtR_split (t S g h a b c d : ℕ) (ha : a < 256 ^ t) (hc : c < 256 ^ t) :
    wtR (2 * t) S g h (a + 256 ^ t * b) (c + 256 ^ t * d) =
      wtR t S g h a c * wtR t (S / 2 ^ t) (g / 256 ^ t) (h / 256 ^ t) b d := by
  unfold wtR
  rw [two_mul, prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [dig_low t a b i ha (mem_range.1 hi), dig_low t c d i hc (mem_range.1 hi)]
  · refine prod_congr rfl fun i _ => ?_
    rw [dig_high t a b i ha, dig_high t c d i hc, dig_div, dig_div, Nat.testBit_div_two_pow,
      add_comm i t]

theorem wtR_eq_W (m S g h x y : ℕ) : wtR m S g h x y = W m S (pick S g h) (pick S h g) x y := by
  unfold wtR W
  refine prod_congr rfl fun i _ => ?_
  by_cases hs : S.testBit i = true
  · rw [if_pos hs, if_pos hs, pick, pick, if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs, pick, pick, if_neg hs, if_neg hs]

/-- `L` of Lemma 5 is the sum over `ab, cd` of the left factor. -/
theorem Lsum_eq (t S e g h : ℕ) (hA : Adm (2 * t) S g h) :
    Lsum G t S e g h = ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
      ∑ d ∈ range (256 ^ t),
        U G a b c d e * wtL (2 * t) S g h (a + 256 ^ t * b) (c + 256 ^ t * d) := by
  have hN : 0 < 256 ^ t := by positivity
  have hM : 256 ^ (2 * t) = 256 ^ t * 256 ^ t := by rw [two_mul, pow_add]
  rw [sum_pair _ hN]
  simp only [sum_pair _ hN, Nat.mod_add_div]
  rw [← hM]
  have := enum (2 * t) S (fun i => dig g i) (fun i => dig h i)
    (fun i hi hS => ne_of_lt (hA i hi hS)) (fun σ => mix (2 * t) σ g h) (fun σ => mix (2 * t) σ h g)
    (fun σ _ _ => ⟨mix_lt _ _ _ _, fun i hi => by rw [dig_mix _ _ _ _ _ hi, pick]⟩)
    (fun σ _ _ => ⟨mix_lt _ _ _ _, fun i hi => by rw [dig_mix _ _ _ _ _ hi, pick]⟩)
    (fun x y => U G (x % 256 ^ t) (x / 256 ^ t) (y % 256 ^ t) (y / 256 ^ t) e)
  exact this.symm

/-- One half of `R` in Lemma 5 is the sum over a pair of vertices of its factor. -/
theorem half_eq (t S g h e f : ℕ) (hA : ∀ i < t, S.testBit i = false → dig g i < dig h i) :
    half G t S g h e f = ∑ a ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
      A G a f * A G c e * A G c f * wtR t S g h a c := by
  simp only [wtR_eq_W]
  have key : ∀ τ, Nat.land τ S = 0 → ∀ i, τ.testBit i = true → S.testBit i = false := by
    intro τ hτ i hi
    have := (land_eq_zero.1 hτ) i
    simpa [hi] using this
  have := enum t S (pick S g h) (pick S h g)
    (fun i hi hS => by rw [pick, pick, if_neg (by simp [hS]), if_neg (by simp [hS])]
                       exact ne_of_lt (hA i hi hS))
    (fun τ => mix t (S ||| τ) g h) (fun τ => mix t (S ||| τ) h g)
    (fun τ _ hτ => ⟨mix_lt _ _ _ _, fun i hi => by
      rw [dig_mix _ _ _ _ _ hi, pick, pick, pick, Nat.testBit_or]
      have k := key τ hτ i
      cases hs : S.testBit i <;> cases ht : τ.testBit i <;> simp_all⟩)
    (fun τ _ hτ => ⟨mix_lt _ _ _ _, fun i hi => by
      rw [dig_mix _ _ _ _ _ hi, pick, pick, pick, Nat.testBit_or]
      have k := key τ hτ i
      cases hs : S.testBit i <;> cases ht : τ.testBit i <;> simp_all⟩)
    (fun x y => A G x f * A G y e * A G y f)
  rw [this, half]
  simp only [wtR_eq_W]

/-- `R` of Lemma 5 is the sum over `f, a'b', c'd'` of the right factor. -/
theorem Rsum_eq (t S e g h : ℕ) (hA : Adm (2 * t) S g h) :
    Rsum G t S e g h = ∑ f ∈ range (256 ^ t), ∑ a' ∈ range (256 ^ t), ∑ b' ∈ range (256 ^ t),
      ∑ c' ∈ range (256 ^ t), ∑ d' ∈ range (256 ^ t),
        P G a' b' c' d' e f * wtR (2 * t) S g h (a' + 256 ^ t * b') (c' + 256 ^ t * d') := by
  unfold Rsum
  refine sum_congr rfl fun f _ => ?_
  rw [half_eq G t S g h e f (fun i hi hS => hA i (by omega) hS),
    half_eq G t (S / 2 ^ t) (g / 256 ^ t) (h / 256 ^ t) e f (fun i hi hS => by
      rw [dig_div, dig_div]
      rw [Nat.testBit_div_two_pow] at hS
      exact hA (t + i) (by omega) (by rwa [add_comm]))]
  rw [mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a' ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => sum_congr rfl fun c' hc => sum_congr rfl fun d' _ => ?_
  rw [wtR_split t S g h a' b' c' d' (mem_range.1 ha) (mem_range.1 hc), P]
  ring

/-- Reordering four nested sums. -/
theorem reorder {α β γ δ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ)
    (F : α → β → γ → δ → ℤ) :
    ∑ e ∈ s₁, ∑ gh ∈ s₂, ∑ L ∈ s₃, ∑ V ∈ s₄, F e gh L V =
      ∑ L ∈ s₃, ∑ e ∈ s₁, ∑ V ∈ s₄, ∑ gh ∈ s₂, F e gh L V := by
  refine (sum_congr rfl fun e _ => sum_comm).trans ?_
  refine (sum_congr rfl fun e _ => sum_congr rfl fun L _ => sum_comm).trans ?_
  exact sum_comm

/-- At most `2^15` pairs of characters `u < v`. -/
theorem card_lt_pairs : ((univ : Finset (Fin 256 × Fin 256)).filter fun p => p.1 < p.2).card ≤ 2 ^ 15 := by
  have hswap : ((univ : Finset (Fin 256 × Fin 256)).filter fun p => p.2 < p.1).card =
      ((univ : Finset (Fin 256 × Fin 256)).filter fun p => p.1 < p.2).card := by
    apply card_nbij' Prod.swap Prod.swap <;> intro p <;> simp
  have hdisj : Disjoint ((univ : Finset (Fin 256 × Fin 256)).filter fun p => p.1 < p.2)
      ((univ : Finset (Fin 256 × Fin 256)).filter fun p => p.2 < p.1) := by
    rw [disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have := card_union_of_disjoint hdisj
  have hle := card_le_univ (((univ : Finset (Fin 256 × Fin 256)).filter fun p => p.1 < p.2) ∪
    ((univ : Finset (Fin 256 × Fin 256)).filter fun p => p.2 < p.1))
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  omega

end Factored

open Factored in
theorem Zf_eq (t S : ℕ) (hS : S < 2 ^ (2 * t)) : Zf G t S = ZS G t (setOf (2 * t) S) := by
  have _ := hS
  have hM : 256 ^ (2 * t) = 256 ^ t * 256 ^ t := by rw [two_mul, pow_add]
  calc Zf G t S = ∑ e ∈ range (256 ^ t),
        ∑ gh ∈ range (256 ^ t * 256 ^ t) ×ˢ range (256 ^ t * 256 ^ t),
        ∑ L ∈ range (256 ^ t) ×ˢ range (256 ^ t) ×ˢ range (256 ^ t) ×ˢ range (256 ^ t),
        ∑ V ∈ range (256 ^ t) ×ˢ range (256 ^ t) ×ˢ range (256 ^ t) ×ˢ range (256 ^ t) ×ˢ
          range (256 ^ t),
          if Adm (2 * t) S gh.1 gh.2 then
            (U G L.1 L.2.1 L.2.2.1 L.2.2.2 e *
              wtL (2 * t) S gh.1 gh.2 (L.1 + 256 ^ t * L.2.1) (L.2.2.1 + 256 ^ t * L.2.2.2)) *
            (P G V.2.1 V.2.2.1 V.2.2.2.1 V.2.2.2.2 e V.1 *
              wtR (2 * t) S gh.1 gh.2 (V.2.1 + 256 ^ t * V.2.2.1)
                (V.2.2.2.1 + 256 ^ t * V.2.2.2.2))
          else 0 := by
        unfold Zf
        refine sum_congr rfl fun e _ => ?_
        simp only [sum_product]
        refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
        by_cases hA : Adm (2 * t) S g h
        · rw [if_pos hA, Lsum_eq G t S e g h hA, Rsum_eq G t S e g h hA]
          simp only [if_pos hA, sum_mul]
          simp only [mul_sum]
        · simp [hA]
    _ = ZS G t (setOf (2 * t) S) := by
        rw [reorder]
        unfold ZS
        simp (config := {maxSteps := 2000000}) only [sum_product]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
          sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ =>
          sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => sum_congr rfl fun c' _ =>
          sum_congr rfl fun d' _ => ?_
        rw [swap_num, hM, mul_sum, sum_mul]
        refine sum_congr rfl fun g _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun h _ => ?_
        split_ifs
        · ring
        · simp
open Factored in

/-- The number of admissible pairs `(g, h)` is at most `2 ^ (16 |S|) * 2 ^ (15 (ℓ - |S|))`
(as `q ^ 2 = 2 ^ 16` and `q (q - 1) / 2 < 2 ^ 15`). -/
theorem card_adm_le (t S : ℕ) :
    ((range (256 ^ t * 256 ^ t) ×ˢ range (256 ^ t * 256 ^ t)).filter
        fun p => Adm (2 * t) S p.1 p.2).card ≤
      2 ^ (16 * pop (2 * t) S) * 2 ^ (15 * (2 * t - pop (2 * t) S)) := by
  have hM : 256 ^ (2 * t) = 256 ^ t * 256 ^ t := by rw [two_mul, pow_add]
  let T : Fin (2 * t) → Finset (Fin 256 × Fin 256) := fun i =>
    if S.testBit i then univ else univ.filter fun p => p.1 < p.2
  calc _ ≤ (Fintype.piFinset T).card := by
        apply card_le_card_of_injOn (fun p i => (str (2 * t) p.1 i, str (2 * t) p.2 i))
        · rintro ⟨g, h⟩ hp
          simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp
          simp only [mem_coe, Fintype.mem_piFinset, T]
          intro i
          split_ifs with hs
          · simp
          · simp only [mem_filter, mem_univ, true_and, Fin.lt_def, str]
            exact hp.2 i i.2 (by simpa using hs)
        · rintro ⟨g₁, h₁⟩ hp₁ ⟨g₂, h₂⟩ hp₂ heq
          simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp₁ hp₂
          have hd : ∀ i < 2 * t, dig g₁ i = dig g₂ i ∧ dig h₁ i = dig h₂ i := by
            intro i hi
            have := congrFun heq ⟨i, hi⟩
            simp only [Prod.mk.injEq, str] at this
            exact ⟨congrArg Fin.val this.1, congrArg Fin.val this.2⟩
          rw [← hM] at hp₁ hp₂
          simp only [Prod.mk.injEq]
          exact ⟨eq_of_dig _ _ _ hp₁.1.1 hp₂.1.1 fun i hi => (hd i hi).1,
            eq_of_dig _ _ _ hp₁.1.2 hp₂.1.2 fun i hi => (hd i hi).2⟩
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ i : Fin (2 * t), (if S.testBit i then 2 ^ 16 else 2 ^ 15) := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        simp only [T]
        split_ifs
        · simp
        · exact card_lt_pairs
    _ = _ := by
        rw [prod_ite, prod_const, prod_const, ← pow_mul, ← pow_mul, mul_comm 16, mul_comm 15]
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * t))))
          (fun i => S.testBit i = true)
        rw [card_univ, Fintype.card_fin] at h1
        have h2 : pop (2 * t) S = (univ.filter fun i : Fin (2 * t) => S.testBit i = true).card := rfl
        congr 2 <;> omega



end Lax158776Proofs.Model
