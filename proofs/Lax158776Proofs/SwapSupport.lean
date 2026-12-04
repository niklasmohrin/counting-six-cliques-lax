import Lax158776.SwapSupport
import Mathlib

namespace Lax158776Proofs.SwapSupport

open Lax158776.SwapDecomposition Lax158776.SwapSupport

/-- The factor of the swap term at index `i`, as a function of `(s_i, w_i)` and `(s'_i, w'_i)`. -/
def localFactor {ℓ q : ℕ} (S : Finset (Fin ℓ)) (i : Fin ℓ)
    (p : (Fin q × Fin q) × (Fin q × Fin q)) : ℤ :=
  if i ∈ S then iv (p.1.1 = p.2.2 ∧ p.1.2 = p.2.1)
  else iv (p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) - iv (p.1.1 = p.2.2 ∧ p.1.2 = p.2.1)

/-- A nonzero swap term has all its local factors nonzero. -/
theorem localFactor_ne_zero {q ℓ : ℕ} {S : Finset (Fin ℓ)} {s w s' w' : Fin ℓ → Fin q}
    (h : swapTerm S s w s' w' ≠ 0) (i : Fin ℓ) :
    localFactor S i ((s i, w i), (s' i, w' i)) ≠ 0 := by
  unfold swapTerm at h
  have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h)
  have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
  unfold localFactor
  by_cases hi : i ∈ S
  · rw [if_pos hi]; exact h1 i hi
  · rw [if_neg hi]; exact h2 i (Finset.mem_compl.mpr hi)

/-- At an index of `S`, a nonzero local factor forces `s_i = w'_i`. -/
theorem eq_of_localFactor_ne_zero {q ℓ : ℕ} {S : Finset (Fin ℓ)} {i : Fin ℓ} (hi : i ∈ S)
    {p : (Fin q × Fin q) × (Fin q × Fin q)} (h : localFactor S i p ≠ 0) :
    p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 := by
  unfold localFactor iv at h
  rw [if_pos hi] at h
  by_contra hc
  exact h (if_neg hc)

/-- Quadruples whose second pair is a fixed function of the first are at most `q ^ 2` in number. -/
theorem card_graph_le {q : ℕ} (f : Fin q × Fin q → Fin q × Fin q) :
    (Finset.univ.filter fun p : (Fin q × Fin q) × (Fin q × Fin q) => p.2 = f p.1).card ≤ q ^ 2 := by
  calc _ ≤ (Finset.univ : Finset (Fin q × Fin q)).card := by
          apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
          intro x hx y hy hxy
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
          exact Prod.ext hxy (by rw [hx, hy, hxy])
    _ = q ^ 2 := by simp [sq]

/-- The number of quadruples with a nonzero local factor at index `i`. -/
theorem card_localFactor_le {q ℓ : ℕ} (S : Finset (Fin ℓ)) (i : Fin ℓ) :
    (Finset.univ.filter fun p : (Fin q × Fin q) × (Fin q × Fin q) =>
        localFactor S i p ≠ 0).card ≤ if i ∈ S then q ^ 2 else 2 * q ^ 2 := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    refine le_trans (Finset.card_le_card ?_) (card_graph_le fun x => (x.2, x.1))
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨h1, h2⟩ := eq_of_localFactor_ne_zero hi hp
    exact Prod.ext h2.symm h1.symm
  · rw [if_neg hi]
    have hsub : (Finset.univ.filter fun p : (Fin q × Fin q) × (Fin q × Fin q) =>
        localFactor S i p ≠ 0) ⊆
        (Finset.univ.filter fun p : (Fin q × Fin q) × (Fin q × Fin q) => p.2 = id p.1) ∪
        (Finset.univ.filter fun p : (Fin q × Fin q) × (Fin q × Fin q) =>
          p.2 = Prod.swap p.1) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, id] at hp ⊢
      unfold localFactor iv at hp
      rw [if_neg hi] at hp
      by_contra hc
      push Not at hc
      rw [if_neg (fun h => hc.1 (Prod.ext h.1.symm h.2.symm)),
        if_neg (fun h => hc.2 (Prod.ext h.2.symm h.1.symm))] at hp
      exact hp rfl
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ q ^ 2 + q ^ 2 := add_le_add (card_graph_le (q := q) _) (card_graph_le (q := q) _)
      _ = 2 * q ^ 2 := by ring

/-- A product over `Fin ℓ` of a quantity depending only on membership in `S`. -/
theorem prod_ite_mem_eq {ℓ : ℕ} (S : Finset (Fin ℓ)) (a b : ℕ) :
    ∏ i, (if i ∈ S then a else b) = a ^ S.card * b ^ (ℓ - S.card) := by
  rw [Finset.prod_ite]
  have e1 : Finset.univ.filter (· ∈ S) = S := by ext; simp
  have e2 : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
  rw [e1, e2, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/--
---
conclusion: Lax158776.SwapSupport.card_support_nonempty_le
---
A pair `(s, w')` with nonempty support satisfies `s_i = w'_i` for every `i ∈ S`, so it is
determined by its values on `S` (one string) and on the complement of `S` (two strings).
-/
theorem card_support_nonempty_le {q ℓ : ℕ} (S : Finset (Fin ℓ)) :
    (Finset.univ.filter fun p : (Fin ℓ → Fin q) × (Fin ℓ → Fin q) =>
        (Lax158776.SwapSupport.support S p.1 p.2).Nonempty).card ≤ q ^ (2 * ℓ - S.card) := by
  classical
  let T : Fin ℓ → Finset (Fin q × Fin q) := fun i =>
    if i ∈ S then Finset.univ.filter (fun x => x.1 = x.2) else Finset.univ
  have hT : ∀ i, (T i).card ≤ if i ∈ S then q else q ^ 2 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [T, if_pos hi]
      calc _ ≤ (Finset.univ : Finset (Fin q)).card := by
              apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
              intro x hx y hy hxy
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
              exact Prod.ext hxy (by rw [← hx, ← hy, hxy])
        _ = q := by simp
    · simp [T, hi, sq]
  calc _ ≤ (Fintype.piFinset T).card := by
        apply Finset.card_le_card_of_injOn (fun p i => (p.1 i, p.2 i))
        · intro p hp
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
          obtain ⟨⟨w, s'⟩, hx⟩ := hp
          simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_coe, Fintype.mem_piFinset]
          intro i
          by_cases hi : i ∈ S
          · have := eq_of_localFactor_ne_zero hi (localFactor_ne_zero hx i)
            simpa [T, hi] using this.1
          · simp [T, hi]
        · intro x _ y _ hxy
          have := congrFun hxy
          exact Prod.ext (funext fun i => (Prod.ext_iff.mp (this i)).1)
            (funext fun i => (Prod.ext_iff.mp (this i)).2)
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ i, (if i ∈ S then q else q ^ 2) := Finset.prod_le_prod' fun i _ => hT i
    _ = q ^ (2 * ℓ - S.card) := by
        rw [prod_ite_mem_eq, ← pow_mul, ← pow_add]
        have := S.card_le_univ
        rw [Fintype.card_fin] at this
        congr 1
        omega

/--
---
conclusion: Lax158776.SwapSupport.sum_card_support_le
---
The total size of the supports counts quadruples `(s, w, s', w')` with a nonzero swap term; at each
index the local factor is nonzero for at most `q²` choices if the index is in `S` and at most
`2q²` choices otherwise.
-/
theorem sum_card_support_le {q ℓ : ℕ} (S : Finset (Fin ℓ)) :
    ∑ s : Fin ℓ → Fin q, ∑ w' : Fin ℓ → Fin q, (Lax158776.SwapSupport.support S s w').card ≤
      q ^ (2 * ℓ) * 2 ^ (ℓ - S.card) := by
  classical
  let T : Fin ℓ → Finset ((Fin q × Fin q) × (Fin q × Fin q)) := fun i =>
    Finset.univ.filter fun p => localFactor S i p ≠ 0
  let B := Finset.univ.filter fun x :
      ((Fin ℓ → Fin q) × (Fin ℓ → Fin q)) × ((Fin ℓ → Fin q) × (Fin ℓ → Fin q)) =>
    swapTerm S x.1.1 x.2.1 x.2.2 x.1.2 ≠ 0
  have hB : ∑ s : Fin ℓ → Fin q, ∑ w' : Fin ℓ → Fin q, (support S s w').card = B.card := by
    simp only [B, support, Finset.card_filter, Fintype.sum_prod_type]
  rw [hB]
  calc B.card ≤ (Fintype.piFinset T).card := by
        apply Finset.card_le_card_of_injOn
          (fun x i => ((x.1.1 i, x.2.1 i), (x.2.2 i, x.1.2 i)))
        · intro x hx
          simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
          simp only [Finset.mem_coe, Fintype.mem_piFinset]
          intro i
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact localFactor_ne_zero hx i
        · intro x _ y _ hxy
          have := congrFun hxy
          simp only [Prod.ext_iff] at this
          ext i <;> simp [this i]
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ i, (if i ∈ S then q ^ 2 else 2 * q ^ 2) :=
        Finset.prod_le_prod' fun i _ => card_localFactor_le S i
    _ = q ^ (2 * ℓ) * 2 ^ (ℓ - S.card) := by
        rw [prod_ite_mem_eq, mul_pow, ← pow_mul, ← pow_mul, mul_left_comm, ← pow_add, mul_comm]
        have := S.card_le_univ
        rw [Fintype.card_fin] at this
        congr 2
        omega

end Lax158776Proofs.SwapSupport
