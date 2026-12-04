import Lax158776.SwapFactorization
import Mathlib

namespace Lax158776Proofs.SwapFactorization

open Lax158776.SwapDecomposition Lax158776.SwapFactorization

/-- Identity (1): the swapped indicator as a sum over `g, h` of a product of indicators. -/
theorem iv_swap_eq_sum {q : ℕ} (x y x' y' : Fin q) :
    iv (x = y' ∧ y = x') = ∑ g : Fin q, ∑ h : Fin q, iv (x = g ∧ y = h) * iv (x' = h ∧ y' = g) := by
  rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp [iv, eq_comm, and_comm]
  · intro h _ hh; simp [iv, Ne.symm hh]
  · simp
  · intro g _ hg
    apply Finset.sum_eq_zero
    intro h _; simp [iv, Ne.symm hg]
  · simp

/-- Identity (2): the difference of the straight and swapped indicators as a sum over
`g < h` of products of anti-commutative indicators. -/
theorem iv_sub_eq_sum {q : ℕ} (x y x' y' : Fin q) :
    iv (x = x' ∧ y = y') - iv (x = y' ∧ y = x') =
      ∑ g : Fin q, ∑ h : Fin q,
        if g < h then antiComm g h x y * antiComm g h x' y' else 0 := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp only [if_pos hxy, antiComm, and_self, if_true, one_mul, iv]
      by_cases h1 : x' = x ∧ y' = y
      · obtain ⟨rfl, rfl⟩ := h1; simp [hxy.ne']
      · by_cases h2 : x' = y ∧ y' = x
        · obtain ⟨rfl, rfl⟩ := h2; simp [hxy.ne', hxy.ne]
        · rw [if_neg h1, if_neg h2]
          simp only [eq_comm (a := x), eq_comm (a := y)]
          rw [if_neg (fun h => h1 ⟨h.1, h.2⟩), if_neg (fun h => h2 ⟨h.2, h.1⟩)]
          simp
    · intro h _ hh
      split_ifs with hlt
      · simp [antiComm, Ne.symm hh, hlt.ne]
      · rfl
    · simp
    · intro g _ hg
      apply Finset.sum_eq_zero
      intro h _
      split_ifs with hlt
      · have : antiComm g h x y = 0 := by
          unfold antiComm
          rw [if_neg (fun hc => hg hc.1.symm), if_neg]
          rintro ⟨rfl, rfl⟩
          exact absurd (lt_trans hxy hlt) (lt_irrefl _)
        simp [this]
      · rfl
    · simp
  · subst hxy
    have h0 : ∀ g h : Fin q, g < h → antiComm g h x x = 0 := by
      intro g h hlt
      unfold antiComm
      rw [if_neg, if_neg]
      · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hlt
      · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hlt
    rw [Finset.sum_eq_zero]
    · unfold iv
      by_cases h1 : x = x' ∧ x = y'
      · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩]; simp
      · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2, h.1⟩)]; simp
    · intro g _
      apply Finset.sum_eq_zero
      intro h _
      split_ifs with hlt
      · simp [h0 g h hlt]
      · rfl
  · rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · simp only [if_pos hxy, antiComm]
      rw [if_neg (fun h => hxy.ne h.1.symm), if_pos ⟨trivial, trivial⟩]
      unfold iv
      by_cases h1 : x' = x ∧ y' = y
      · obtain ⟨rfl, rfl⟩ := h1; simp [hxy.ne', hxy.ne]
      · by_cases h2 : x' = y ∧ y' = x
        · obtain ⟨rfl, rfl⟩ := h2; simp [hxy.ne', hxy.ne]
        · rw [if_neg h1, if_neg h2]
          rw [if_neg (fun h => h1 ⟨h.1.symm, h.2.symm⟩), if_neg (fun h => h2 ⟨h.2.symm, h.1.symm⟩)]
          simp
    · intro h _ hh
      split_ifs with hlt
      · have : antiComm y h x y = 0 := by
          unfold antiComm
          rw [if_neg (fun hc => hxy.ne hc.1.symm), if_neg (fun hc => hh hc.1.symm)]
        simp [this]
      · rfl
    · simp
    · intro g _ hg
      apply Finset.sum_eq_zero
      intro h _
      split_ifs with hlt
      · have : antiComm g h x y = 0 := by
          unfold antiComm
          rw [if_neg, if_neg (fun hc => hg hc.2.symm)]
          rintro ⟨rfl, rfl⟩
          exact absurd (lt_trans hxy hlt) (lt_irrefl _)
        simp [this]
      · rfl
    · simp


/-- The per-index summand of the factorization. -/
def factor {q ℓ : ℕ} (S : Finset (Fin ℓ)) (s w s' w' : Fin ℓ → Fin q) (i : Fin ℓ)
    (g h : Fin q) : ℤ :=
  if i ∈ S then iv (s i = g ∧ w i = h) * iv (s' i = h ∧ w' i = g)
  else if g < h then antiComm g h (s i) (w i) * antiComm g h (s' i) (w' i) else 0

/-- The swap term is the product over indices of per-index sums. -/
theorem swapTerm_eq_prod_sum {q ℓ : ℕ} (S : Finset (Fin ℓ)) (s w s' w' : Fin ℓ → Fin q) :
    swapTerm S s w s' w' = ∏ i, ∑ g : Fin q, ∑ h : Fin q, factor S s w s' w' i g h := by
  have : ∀ i, ∑ g : Fin q, ∑ h : Fin q, factor S s w s' w' i g h =
      if i ∈ S then iv (s i = w' i ∧ w i = s' i)
      else iv (s i = s' i ∧ w i = w' i) - iv (s i = w' i ∧ w i = s' i) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [factor, if_pos hi]; exact (iv_swap_eq_sum _ _ _ _).symm
    · simp only [factor, if_neg hi]; exact (iv_sub_eq_sum _ _ _ _).symm
  simp only [this, Finset.prod_ite, swapTerm]
  congr 2 <;> ext i <;> simp

/-- The product of the per-index summands at `(g, h)` is the summand of Lemma 3. -/
theorem prod_factor {q ℓ : ℕ} (S : Finset (Fin ℓ)) (s w s' w' g h : Fin ℓ → Fin q) :
    ∏ i, factor S s w s' w' i (g i) (h i) =
      if ∀ i ∉ S, g i < h i then
        ((∏ i ∈ S, iv (s i = g i ∧ w i = h i)) *
            ∏ i ∈ Sᶜ, antiComm (g i) (h i) (s i) (w i)) *
          ((∏ i ∈ S, iv (s' i = h i ∧ w' i = g i)) *
            ∏ i ∈ Sᶜ, antiComm (g i) (h i) (s' i) (w' i))
      else 0 := by
  split_ifs with hc
  · have : ∀ i, factor S s w s' w' i (g i) (h i) =
        if i ∈ S then iv (s i = g i ∧ w i = h i) * iv (s' i = h i ∧ w' i = g i)
        else antiComm (g i) (h i) (s i) (w i) * antiComm (g i) (h i) (s' i) (w' i) := by
      intro i
      by_cases hi : i ∈ S
      · simp [factor, hi]
      · simp [factor, hi, hc i hi]
    simp only [this, Finset.prod_ite]
    have e1 : Finset.univ.filter (· ∈ S) = S := by ext; simp
    have e2 : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
    rw [e1, e2, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  · push Not at hc
    obtain ⟨i, hi, hgh⟩ := hc
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [factor, hi, not_lt.mpr hgh]

/--
---
conclusion: Lax158776.SwapFactorization.swapTerm_eq_sum
---
Each factor of the swap term is expanded by identity (1) at indices in `S` and identity (2)
elsewhere; multiplying out the product of sums gives a sum over pairs of strings `g, h`.
-/
theorem swapTerm_eq_sum {q ℓ : ℕ} (S : Finset (Fin ℓ)) (s w s' w' : Fin ℓ → Fin q) :
    Lax158776.SwapDecomposition.swapTerm S s w s' w' =
      ∑ g : Fin ℓ → Fin q, ∑ h : Fin ℓ → Fin q,
        if ∀ i ∉ S, g i < h i then
          ((∏ i ∈ S, Lax158776.SwapDecomposition.iv (s i = g i ∧ w i = h i)) *
              ∏ i ∈ Sᶜ, Lax158776.SwapFactorization.antiComm (g i) (h i) (s i) (w i)) *
            ((∏ i ∈ S, Lax158776.SwapDecomposition.iv (s' i = h i ∧ w' i = g i)) *
              ∏ i ∈ Sᶜ, Lax158776.SwapFactorization.antiComm (g i) (h i) (s' i) (w' i))
        else 0 := by
  rw [swapTerm_eq_prod_sum]
  simp_rw [← prod_factor]
  have : ∀ i, ∑ g : Fin q, ∑ h : Fin q, factor S s w s' w' i g h =
      ∑ p : Fin q × Fin q, factor S s w s' w' i p.1 p.2 := fun i =>
    (Fintype.sum_prod_type' _).symm
  simp_rw [this, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ (fun P => rfl)

end Lax158776Proofs.SwapFactorization
