import Lax158776.SwapDecomposition
import Lax158776.SwapFactorization
import Lax158776.SwapSupport
import Mathlib

/-!
The arithmetic the 6-clique program performs, written as ordinary sums.

The program fixes `q = 256`, a number `t` of digits with `n ≤ N := 256 ^ t`, and
`ℓ = 2 t`. Numbers below `N` are vertices (vertices `≥ n` are isolated), numbers
below `N ^ 2` are vertex pairs `a + N b` read as strings of `ℓ` base-256 digits, and
numbers below `2 ^ ℓ` are subsets of the index set, as bitmasks.

* `ZS` is the term `Z_S` of the paper, with the swap term of the concept.
* `Zf` is the factored evaluation (Lemma 5), exactly as the program enumerates it.
* `Zd` is the direct evaluation (Lemma 6), exactly as the program enumerates it.

The main identities are `sum_ZS` (`∑_S Z_S = 6! · #6-cliques`), `Zf_eq` and `Zd_eq`.
The counting lemmas `card_adm_le`, `card_agree_le`, `sum_radixProd_le` bound the
number of iterations of the program's inner loops.
-/

namespace Lax158776Proofs.Model

open Finset Classical
open Lax158776.SwapDecomposition Lax158776.SwapFactorization Lax158776.SwapSupport

/-! ### Digits, strings, bitmasks -/

/-- Digit `i` of `x` in base 256. -/
def dig (x i : ℕ) : ℕ := x / 256 ^ i % 256

/-- The string of the first `ℓ` base-256 digits of `x`. -/
def str (ℓ x : ℕ) : Fin ℓ → Fin 256 := fun i => ⟨dig x i, Nat.mod_lt _ (by norm_num)⟩

/-- The subset of `[ℓ]` with bitmask `S`. -/
def setOf (ℓ S : ℕ) : Finset (Fin ℓ) := univ.filter fun i => S.testBit i

/-- The number of set bits of `S` below `ℓ`, i.e. `|S|`. -/
def pop (ℓ S : ℕ) : ℕ := (setOf ℓ S).card

/-! ### The graph -/

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Adjacency of two numbers, which is `0` unless both are vertices of `G`. -/
noncomputable def A (u v : ℕ) : ℤ :=
  if h : u < n ∧ v < n then (if G.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ then 1 else 0) else 0

/-- `{a, b, c, d}` is a 4-clique and `ae, be ∈ E(G)`. -/
noncomputable def U (a b c d e : ℕ) : ℤ :=
  A G a b * A G a c * A G a d * A G b c * A G b d * A G c d * A G a e * A G b e

/-- `a'f, c'e, c'f, b'f, d'e, d'f, ef ∈ E(G)`. -/
noncomputable def P (a' b' c' d' e f : ℕ) : ℤ :=
  A G a' f * A G c' e * A G c' f * A G b' f * A G d' e * A G d' f * A G e f

/-- The term `Z_S` of the paper, for `N = 256 ^ t`, `ℓ = 2 t`. -/
noncomputable def ZS (t : ℕ) (S : Finset (Fin (2 * t))) : ℤ :=
  ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c ∈ range (256 ^ t),
  ∑ d ∈ range (256 ^ t), ∑ e ∈ range (256 ^ t), ∑ f ∈ range (256 ^ t),
  ∑ a' ∈ range (256 ^ t), ∑ b' ∈ range (256 ^ t), ∑ c' ∈ range (256 ^ t),
  ∑ d' ∈ range (256 ^ t),
    U G a b c d e *
      swapTerm S (str (2 * t) (a + 256 ^ t * b)) (str (2 * t) (c + 256 ^ t * d))
        (str (2 * t) (a' + 256 ^ t * b')) (str (2 * t) (c' + 256 ^ t * d')) *
      P G a' b' c' d' e f


/-! ### The factored evaluation -/

/-- The anti-commutative indicator on numbers. -/
def antiN (g h x y : ℕ) : ℤ := if x = g ∧ y = h then 1 else if x = h ∧ y = g then -1 else 0

/-- Digit `i` of `h` where bit `i` of `σ` is set, of `g` otherwise. -/
def pick (σ g h i : ℕ) : ℕ := if σ.testBit i then dig h i else dig g i

/-- The number whose first `m` digits are `pick σ g h i`. -/
def mix (m σ g h : ℕ) : ℕ := ∑ i ∈ range m, 256 ^ i * pick σ g h i

/-- `g_i < h_i` at every index `i < ℓ` outside `S`. -/
def Adm (ℓ S g h : ℕ) : Prop := ∀ i < ℓ, S.testBit i = false → dig g i < dig h i

/-- The factor of the swap term on the side of `x = ab`, `y = cd`. -/
def wtL (ℓ S g h x y : ℕ) : ℤ :=
  ∏ i ∈ range ℓ, if S.testBit i then iv (dig x i = dig g i ∧ dig y i = dig h i)
    else antiN (dig g i) (dig h i) (dig x i) (dig y i)

/-- The factor of the swap term on the side of `x = a'b'`, `y = c'd'` (first `m` digits). -/
def wtR (m S g h x y : ℕ) : ℤ :=
  ∏ i ∈ range m, if S.testBit i then iv (dig x i = dig h i ∧ dig y i = dig g i)
    else antiN (dig g i) (dig h i) (dig x i) (dig y i)

/-- `L` of Lemma 5: the sum over `ab, cd`, enumerated by the swapped indices `σ ⊆ [ℓ] \ S`. -/
noncomputable def Lsum (t S e g h : ℕ) : ℤ :=
  ∑ σ ∈ range (2 ^ (2 * t)),
    if Nat.land σ S = 0 then
      U G (mix (2 * t) σ g h % 256 ^ t) (mix (2 * t) σ g h / 256 ^ t)
          (mix (2 * t) σ h g % 256 ^ t) (mix (2 * t) σ h g / 256 ^ t) e *
        wtL (2 * t) S g h (mix (2 * t) σ g h) (mix (2 * t) σ h g)
    else 0

/-- One of the two inner sums of `R` in Lemma 5, over the `t` digits of a pair `x, y` of
vertices (`a', c'` or `b', d'`), enumerated by the swapped indices `τ ⊆ [t] \ S`. -/
noncomputable def half (t S g h e f : ℕ) : ℤ :=
  ∑ τ ∈ range (2 ^ t),
    if Nat.land τ S = 0 then
      A G (mix t (S ||| τ) g h) f * A G (mix t (S ||| τ) h g) e *
          A G (mix t (S ||| τ) h g) f *
        wtR t S g h (mix t (S ||| τ) g h) (mix t (S ||| τ) h g)
    else 0

/-- `R` of Lemma 5. The second half uses the upper `t` digits and bits. -/
noncomputable def Rsum (t S e g h : ℕ) : ℤ :=
  ∑ f ∈ range (256 ^ t),
    A G e f * half G t S g h e f * half G t (S / 2 ^ t) (g / 256 ^ t) (h / 256 ^ t) e f

/-- The factored evaluation of `Z_S` (Lemma 5). -/
noncomputable def Zf (t S : ℕ) : ℤ :=
  ∑ e ∈ range (256 ^ t), ∑ g ∈ range (256 ^ t * 256 ^ t), ∑ h ∈ range (256 ^ t * 256 ^ t),
    if Adm (2 * t) S g h then Lsum G t S e g h * Rsum G t S e g h else 0



/-! ### The direct evaluation -/

/-- The swap term `K_S(s, w, s', w')` on numbers, as the program computes it. -/
def KN (ℓ S s w s' w' : ℕ) : ℤ :=
  ∏ i ∈ range ℓ, if S.testBit i then iv (dig s i = dig w' i ∧ dig w i = dig s' i)
    else iv (dig s i = dig s' i ∧ dig w i = dig w' i) - iv (dig s i = dig w' i ∧ dig w i = dig s' i)

/-- `s` and `w'` agree at the indices in `S`. -/
def Agree (ℓ S s w' : ℕ) : Prop := ∀ i < ℓ, S.testBit i = true → dig s i = dig w' i

/-- The radix of index `i` when enumerating the support: `256` free choices `w_i = s'_i`
for `i ∈ S`, `255` choices `w_i = s'_i ≠ s_i` if `s_i = w'_i`, and `1` otherwise. -/
def radix (S s w' i : ℕ) : ℕ :=
  if S.testBit i then 256 else if dig s i = dig w' i then 255 else 1

/-- The number of enumerated pairs `(w, s')`. -/
def radixProd (ℓ S s w' : ℕ) : ℕ := ∏ i ∈ range ℓ, radix S s w' i

/-- Digit `i` of the mixed-radix number `z`. -/
def zdig (S s w' z i : ℕ) : ℕ := z / (∏ j ∈ range i, radix S s w' j) % radix S s w' i

/-- The common value of `w_i` and `s'_i`, or the forced pair, at index `i`: the first
component is `w_i`, the second `s'_i`. -/
def decDigit (S s w' z i : ℕ) : ℕ × ℕ :=
  if S.testBit i then (zdig S s w' z i, zdig S s w' z i)
  else if dig s i = dig w' i then
    (if zdig S s w' z i < dig s i then (zdig S s w' z i, zdig S s w' z i)
      else (zdig S s w' z i + 1, zdig S s w' z i + 1))
  else (dig w' i, dig s i)

/-- The pair `(w, s')` enumerated by `z`. -/
def dec (ℓ S s w' z : ℕ) : ℕ × ℕ :=
  (∑ i ∈ range ℓ, 256 ^ i * (decDigit S s w' z i).1,
   ∑ i ∈ range ℓ, 256 ^ i * (decDigit S s w' z i).2)

/-- The 4-clique test of the direct evaluation. -/
noncomputable def C4 (a b c d : ℕ) : ℤ :=
  A G a b * A G a c * A G a d * A G b c * A G b d * A G c d

/-- The first inner sum of (3), over the support of `K_S` enumerated by `z`. -/
noncomputable def first (t S a b c' d' f : ℕ) : ℤ :=
  ∑ z ∈ range (radixProd (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d')),
    KN (2 * t) S (a + 256 ^ t * b) (dec (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') z).1
        (dec (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') z).2 (c' + 256 ^ t * d') *
      C4 G a b ((dec (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') z).1 % 256 ^ t)
        ((dec (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') z).1 / 256 ^ t) *
      A G ((dec (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') z).2 % 256 ^ t) f *
      A G ((dec (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') z).2 / 256 ^ t) f

/-- The second inner sum of (3). -/
noncomputable def second (t a b c' d' f : ℕ) : ℤ :=
  ∑ e ∈ range (256 ^ t),
    A G a e * A G b e * A G c' e * A G d' e * A G c' f * A G d' f * A G e f

/-- The direct evaluation of `Z_S` (Lemma 6). -/
noncomputable def Zd (t S : ℕ) : ℤ :=
  ∑ a ∈ range (256 ^ t), ∑ b ∈ range (256 ^ t), ∑ c' ∈ range (256 ^ t),
  ∑ d' ∈ range (256 ^ t), ∑ f ∈ range (256 ^ t),
    if Agree (2 * t) S (a + 256 ^ t * b) (c' + 256 ^ t * d') then
      first G t S a b c' d' f * second G t a b c' d' f
    else 0


end Graph



end Lax158776Proofs.Model
