import Lax158776Proofs.Model

/-!
The expansion of the 6-clique count into the terms `Z_S`.
-/

namespace Lax158776Proofs.Model

open Finset Classical
open Lax158776.SwapDecomposition Lax158776.SwapFactorization Lax158776.SwapSupport

variable {n : ℕ} (G : SimpleGraph (Fin n))

namespace Clique

/-- Reindexing bitmasks below `2 ^ ℓ` as subsets of `Fin ℓ`. -/
theorem sum_setOf (ℓ : ℕ) (F : Finset (Fin ℓ) → ℤ) :
    ∑ S ∈ range (2 ^ ℓ), F (setOf ℓ S) = ∑ T : Finset (Fin ℓ), F T := by
  have hinj : Set.InjOn (setOf ℓ) (range (2 ^ ℓ) : Set ℕ) := by
    intro S hS S' hS' h
    simp only [coe_range, Set.mem_Iio] at hS hS'
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < ℓ
    · have := congrArg (fun T => (⟨i, hi⟩ : Fin ℓ) ∈ T) h
      simpa [setOf] using this
    · rw [not_lt] at hi
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) hi)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hS' (Nat.pow_le_pow_right (by norm_num) hi))]
  have himg : (range (2 ^ ℓ)).image (setOf ℓ) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, card_range, Fintype.card_finset, Fintype.card_fin]
  rw [← sum_image hinj, himg]

/-- Numbers with the same first `ℓ` base-256 digits agree modulo `256 ^ ℓ`. -/
theorem mod_eq_of_dig (x y : ℕ) : ∀ ℓ, (∀ i < ℓ, dig x i = dig y i) → x % 256 ^ ℓ = y % 256 ^ ℓ
  | 0, _ => by simp [Nat.mod_one]
  | ℓ + 1, h => by
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, mod_eq_of_dig x y ℓ (fun i hi => h i (by omega))]
    have := h ℓ (by omega)
    simp only [dig] at this
    rw [this]

/-- For vertices below `N = 256 ^ t`, the string of `a + N b` determines `a` and `b`. -/
theorem pair_eq {t a b a' b' : ℕ} (ha : a < 256 ^ t) (hb : b < 256 ^ t) (ha' : a' < 256 ^ t)
    (hb' : b' < 256 ^ t) (h : str (2 * t) (a + 256 ^ t * b) = str (2 * t) (a' + 256 ^ t * b')) :
    a = a' ∧ b = b' := by
  have hd : ∀ i < 2 * t, dig (a + 256 ^ t * b) i = dig (a' + 256 ^ t * b') i := by
    intro i hi
    have := congrFun h ⟨i, hi⟩
    exact congrArg Fin.val this
  have hm := mod_eq_of_dig _ _ _ hd
  have hlt : ∀ x y, x < 256 ^ t → y < 256 ^ t → x + 256 ^ t * y < 256 ^ (2 * t) := by
    intro x y hx hy
    rw [two_mul, pow_add]
    calc x + 256 ^ t * y < 256 ^ t + 256 ^ t * y := by omega
      _ = 256 ^ t * (y + 1) := by ring
      _ ≤ 256 ^ t * 256 ^ t := Nat.mul_le_mul_left _ hy
  rw [Nat.mod_eq_of_lt (hlt a b ha hb), Nat.mod_eq_of_lt (hlt a' b' ha' hb')] at hm
  have hpos : 0 < 256 ^ t := by positivity
  constructor
  · have := congrArg (· % 256 ^ t) hm
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  · have := congrArg (· / 256 ^ t) hm
    simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha'] at this
    simpa using this



/-- Summing `Z_S` over all `S` collapses the swap terms to `∑ U · P` over six vertices. -/
theorem sum_ZS_eq (t : ℕ) :
    ∑ T : Finset (Fin (2 * t)), ZS G t T =
      ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
      ∑ d ∈ range (256 ^ t), ∑ e ∈ range (256 ^ t), ∑ f ∈ range (256 ^ t),
        U G a b c d e * P G a b c d e f := by
  calc ∑ T : Finset (Fin (2 * t)), ZS G t T
      = ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
        ∑ d ∈ range (256 ^ t), ∑ e ∈ range (256 ^ t), ∑ f ∈ range (256 ^ t),
        ∑ a' ∈ range (256 ^ t), ∑ b' ∈ range (256 ^ t), ∑ c' ∈ range (256 ^ t),
        ∑ d' ∈ range (256 ^ t),
          U G a b c d e *
            iv (str (2 * t) (a + 256 ^ t * b) = str (2 * t) (a' + 256 ^ t * b') ∧
              str (2 * t) (c + 256 ^ t * d) = str (2 * t) (c' + 256 ^ t * d')) *
            P G a' b' c' d' e f := by
        simp only [ZS]
        iterate 10 (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_)
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← iv_eq_sum_swapTerm]
    _ = _ := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
          sum_congr rfl fun d hd => sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
        simp only [mem_range] at ha hb hc hd
        have key : ∀ a' ∈ range (256 ^ t), ∀ b' ∈ range (256 ^ t), ∀ c' ∈ range (256 ^ t),
            ∀ d' ∈ range (256 ^ t),
            U G a b c d e *
              iv (str (2 * t) (a + 256 ^ t * b) = str (2 * t) (a' + 256 ^ t * b') ∧
                str (2 * t) (c + 256 ^ t * d) = str (2 * t) (c' + 256 ^ t * d')) *
              P G a' b' c' d' e f =
            if a = a' then (if b = b' then (if c = c' then (if d = d' then
              U G a b c d e * P G a b c d e f else 0) else 0) else 0) else 0 := by
          intro a' ha' b' hb' c' hc' d' hd'
          simp only [mem_range] at ha' hb' hc' hd'
          by_cases h1 : str (2 * t) (a + 256 ^ t * b) = str (2 * t) (a' + 256 ^ t * b')
          · by_cases h2 : str (2 * t) (c + 256 ^ t * d) = str (2 * t) (c' + 256 ^ t * d')
            · obtain ⟨rfl, rfl⟩ := pair_eq ha hb ha' hb' h1
              obtain ⟨rfl, rfl⟩ := pair_eq hc hd hc' hd' h2
              simp [iv]
            · have : ¬ (c = c' ∧ d = d') := by rintro ⟨rfl, rfl⟩; exact h2 rfl
              simp only [iv, h2, and_false, if_false, mul_zero, zero_mul]
              split_ifs <;> simp_all
          · have : ¬ (a = a' ∧ b = b') := by rintro ⟨rfl, rfl⟩; exact h1 rfl
            simp only [iv, h1, false_and, if_false, mul_zero, zero_mul]
            split_ifs <;> simp_all
        rw [sum_congr rfl fun a' ha' => sum_congr rfl fun b' hb' => sum_congr rfl fun c' hc' =>
          sum_congr rfl fun d' hd' => key a' ha' b' hb' c' hc' d' hd']
        simp [Finset.sum_ite_eq, ha, hb, hc, hd]


/-- Ordered 6-tuples of pairwise adjacent vertices number `6!` per 6-clique. -/
theorem card_tuples :
    (univ.filter fun x : Fin 6 → Fin n => ∀ i j, i ≠ j → G.Adj (x i) (x j)).card =
      720 * (G.cliqueFinset 6).card := by
  have hinj : ∀ x : Fin 6 → Fin n, (∀ i j, i ≠ j → G.Adj (x i) (x j)) → Function.Injective x := by
    intro x hx i j hij
    by_contra h
    exact G.loopless.irrefl _ (hij ▸ hx i j h)
  rw [card_eq_sum_card_fiberwise (f := fun x => univ.image x) (t := G.cliqueFinset 6)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun s hs => ?_
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    have hcard : (univ : Finset (Fin 6 ↪ s)).card = 720 := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, hs.card_eq]
      rfl
    rw [← hcard]
    symm
    refine card_bij (fun e _ => fun i => (e i : Fin n)) ?_ ?_ ?_
    · intro e _
      have hsub : univ.image (fun i => (e i : Fin n)) ⊆ s := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        exact (e i).2
      have hej : Function.Injective (fun i => (e i : Fin n)) :=
        fun i j h => e.injective (Subtype.ext h)
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun i j hij => hs.1 (e i).2 (e j).2 (fun h => hij (hej h)), ?_⟩
      apply eq_of_subset_of_card_le hsub
      rw [card_image_of_injective _ hej, hs.card_eq, card_univ, Fintype.card_fin]
    · intro e₁ _ e₂ _ h
      ext i
      exact congrArg Fin.val (congrFun h i)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have hmem : ∀ i, x i ∈ s := fun i => hx.2 ▸ mem_image_of_mem x (mem_univ i)
      refine ⟨⟨fun i => ⟨x i, hmem i⟩, fun i j h => hinj x hx.1 (congrArg Subtype.val h)⟩,
        mem_univ _, rfl⟩
  · intro x hx
    rw [mem_coe] at hx ⊢
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro v hv w hw hvw
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hv hw
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, rfl⟩ := hw
      exact hx i j (fun h => hvw (h ▸ rfl))
    · rw [card_image_of_injective _ (hinj x hx), card_univ, Fintype.card_fin]


/-- Adjacency of two vertices of `G`. -/
theorem A_fin (u v : Fin n) : A G u v = if G.Adj u v then 1 else 0 := by
  simp [A]

/-- On vertices, `U · P` is the indicator that the six vertices are pairwise adjacent. -/
theorem UP_fin (x : Fin 6 → Fin n) :
    U G (x 0) (x 1) (x 2) (x 3) (x 4) * P G (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      if ∀ i j, i ≠ j → G.Adj (x i) (x j) then 1 else 0 := by
  simp only [U, P, A_fin]
  by_cases h : ∀ i j, i ≠ j → G.Adj (x i) (x j)
  · rw [if_pos h]
    simp [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 0 4 (by decide),
      h 0 5 (by decide), h 1 2 (by decide), h 1 3 (by decide), h 1 4 (by decide),
      h 1 5 (by decide), h 2 3 (by decide), h 2 4 (by decide), h 2 5 (by decide),
      h 3 4 (by decide), h 3 5 (by decide), h 4 5 (by decide)]
  · rw [if_neg h]
    simp only [not_forall] at h
    obtain ⟨i, j, hij, hadj⟩ := h
    fin_cases i <;> fin_cases j <;> simp at hij hadj <;>
      (have hadj' := hadj; rw [G.adj_comm] at hadj'; simp [hadj, hadj'])

/-- Adjacency vanishes when the first argument is not a vertex. -/
theorem A_left {u : ℕ} (h : n ≤ u) (v : ℕ) : A G u v = 0 := by
  simp [A]; omega

/-- Adjacency vanishes when the second argument is not a vertex. -/
theorem A_right {v : ℕ} (h : n ≤ v) (u : ℕ) : A G u v = 0 := by
  simp [A]; omega

/-- `U · P` vanishes when one of the six arguments is not a vertex. -/
theorem UP_zero {a b c d e f : ℕ}
    (h : n ≤ a ∨ n ≤ b ∨ n ≤ c ∨ n ≤ d ∨ n ≤ e ∨ n ≤ f) :
    U G a b c d e * P G a b c d e f = 0 := by
  rcases h with h | h | h | h | h | h <;> simp [U, P, A_left G h, A_right G h]

/-- A sum over `range N` of a function vanishing from `n ≤ N` on is a sum over `Fin n`. -/
theorem sum_range_fin {N : ℕ} (hn : n ≤ N) (g : ℕ → ℤ) (hg : ∀ a, n ≤ a → g a = 0) :
    ∑ a ∈ range N, g a = ∑ a : Fin n, g a := by
  rw [← Finset.sum_range, ← sum_subset (range_subset_range.mpr hn)]
  intro a ha hna
  simp only [mem_range, not_lt] at ha hna
  exact hg a hna

/-- A sum over `Fin 6 → Fin n` as six nested sums. -/
theorem sum_fin6 (H : (Fin 6 → Fin n) → ℤ) :
    ∑ x, H x = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, H ![a, b, c, d, e, f] := by
  let eqv : (Fin 6 → Fin n) ≃ Fin n × Fin n × Fin n × Fin n × Fin n × Fin n :=
    { toFun := fun x => (x 0, x 1, x 2, x 3, x 4, x 5)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [← Equiv.sum_comp eqv.symm H]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The sum of `U · P` over six numbers below `N ≥ n` is `720` times the number of 6-cliques. -/
theorem sum_UP {N : ℕ} (hn : n ≤ N) :
    ∑ a ∈ range N, ∑ b ∈ range N, ∑ c ∈ range N,
      ∑ d ∈ range N, ∑ e ∈ range N, ∑ f ∈ range N,
        U G a b c d e * P G a b c d e f = 720 * (G.cliqueFinset 6).card := by
  have hfin : ∑ a ∈ range N, ∑ b ∈ range N, ∑ c ∈ range N,
      ∑ d ∈ range N, ∑ e ∈ range N, ∑ f ∈ range N,
        U G a b c d e * P G a b c d e f =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, ∑ f : Fin n,
        U G a b c d e * P G a b c d e f := by
    rw [sum_range_fin hn]
    swap
    · intro a ha
      exact sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ =>
        sum_eq_zero fun e _ => sum_eq_zero fun f _ => UP_zero G (Or.inl ha)
    refine sum_congr rfl fun a _ => ?_
    rw [sum_range_fin hn]
    swap
    · intro b hb
      exact sum_eq_zero fun c _ => sum_eq_zero fun d _ =>
        sum_eq_zero fun e _ => sum_eq_zero fun f _ => UP_zero G (Or.inr (Or.inl hb))
    refine sum_congr rfl fun b _ => ?_
    rw [sum_range_fin hn]
    swap
    · intro c hc
      exact sum_eq_zero fun d _ => sum_eq_zero fun e _ => sum_eq_zero fun f _ =>
        UP_zero G (Or.inr (Or.inr (Or.inl hc)))
    refine sum_congr rfl fun c _ => ?_
    rw [sum_range_fin hn]
    swap
    · intro d hd
      exact sum_eq_zero fun e _ => sum_eq_zero fun f _ =>
        UP_zero G (Or.inr (Or.inr (Or.inr (Or.inl hd))))
    refine sum_congr rfl fun d _ => ?_
    rw [sum_range_fin hn]
    swap
    · intro e he
      exact sum_eq_zero fun f _ => UP_zero G (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
    refine sum_congr rfl fun e _ => ?_
    exact sum_range_fin hn _ fun f hf => UP_zero G (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf)))))
  rw [hfin]
  have h6 := sum_fin6 (fun x : Fin 6 → Fin n =>
    U G (x 0) (x 1) (x 2) (x 3) (x 4) * P G (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h6
  rw [← h6]
  simp only [UP_fin]
  rw [sum_boole, card_tuples]
  push_cast
  ring


end Clique

/-- `∑_{S ⊆ [ℓ]} Z_S = 6! · #(6-cliques)`, with `S` running over bitmasks. -/
theorem sum_ZS (t : ℕ) (hn : n ≤ 256 ^ t) :
    ∑ S ∈ range (2 ^ (2 * t)), ZS G t (setOf (2 * t) S) = 720 * (G.cliqueSet 6).ncard := by
  rw [Clique.sum_setOf (2 * t) (ZS G t), Clique.sum_ZS_eq, Clique.sum_UP G hn,
    ← SimpleGraph.coe_cliqueFinset, Set.ncard_coe_finset]

end Lax158776Proofs.Model
