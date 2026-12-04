import Lax158776Proofs.Machine.Run

/-!
The 6-clique counting program, as an expression.

The program reads `n` from the first input entry and fixes `t = max 1 ⌈log_256 n⌉`,
`N = 256 ^ t`, `ℓ = 2 t`. Numbers below `N` are vertices, numbers below `N ^ 2` are
strings of `ℓ` base-256 digits, and numbers below `2 ^ ℓ` are subsets of the index set.
It sums `Z_S` divE all `S`, by the factored evaluation if `9 |S| ≤ t` and by the direct
evaluation otherwise, and outputs the sum divided by `6! = 720`. All arithmetic is
modulo `2 ^ w`; signed quantities are represented by their residues.
-/

namespace Lax158776Proofs.Prog

open Lax158776Proofs.Machine Ex

/-! ### Variable names -/

abbrev vn : ℕ := 1
abbrev vt0 : ℕ := 2
abbrev vt : ℕ := 3
abbrev vN : ℕ := 4
abbrev vL : ℕ := 5
abbrev vS : ℕ := 6
abbrev ve : ℕ := 7
abbrev vg : ℕ := 8
abbrev vh : ℕ := 9
abbrev vσ : ℕ := 10
abbrev vx : ℕ := 11
abbrev vy : ℕ := 12
abbrev vi : ℕ := 13
abbrev vj : ℕ := 14
abbrev vf : ℕ := 15
abbrev vτ : ℕ := 16
abbrev va : ℕ := 17
abbrev vb : ℕ := 18
abbrev vc : ℕ := 19
abbrev vd : ℕ := 20
abbrev vs : ℕ := 21
abbrev vw' : ℕ := 22
abbrev vz : ℕ := 23
abbrev vw : ℕ := 24
abbrev vs' : ℕ := 25
abbrev vk : ℕ := 26

/-! ### Arithmetic macros -/

/-- `a + b`. -/
def plus (a b : Ex) : Ex := .bin .add a b
/-- `a - b`, truncated. -/
def minus (a b : Ex) : Ex := .bin .sub a b
/-- `a * b`. -/
def times (a b : Ex) : Ex := .bin .mul a b
/-- `a / b`. -/
def divE (a b : Ex) : Ex := .bin .div a b
/-- `a % b`. -/
def modE (a b : Ex) : Ex := minus a (times b (divE a b))
/-- `2 ^ a`. -/
def pow2 (a : Ex) : Ex := .bin .shl (.lit 1) a
/-- `256 ^ a`. -/
def pow256 (a : Ex) : Ex := pow2 (times (.lit 8) a)
/-- Digit `i` of `x` in base 256. -/
def digE (x i : Ex) : Ex := .bin .and (divE x (pow256 i)) (.lit 255)
/-- Bit `i` of `S`. -/
def bitE (S i : Ex) : Ex := .bin .and (divE S (pow2 i)) (.lit 1)
/-- `if a = b then c else d`. -/
def ifEq (a b c d : Ex) : Ex := .ite (plus (minus a b) (minus b a)) c d
/-- `if a < b then c else d`. -/
def ifLt (a b c d : Ex) : Ex := .ite (minus b a) d c
/-- `-1`. -/
def negOne : Ex := .not (.lit 0)
/-- `[a = b ∧ c = d]`. -/
def iv2 (a b c d : Ex) : Ex := ifEq a b (ifEq c d (.lit 1) (.lit 0)) (.lit 0)

/-! ### Graph access -/

/-- Adjacency of `u` and `v`: the matrix entry if both are vertices, `0` otherwise. -/
def adj (u v : Ex) : Ex :=
  ifLt u (.var vn) (ifLt v (.var vn)
    (.inp (plus (.lit 1) (plus (times (.var vn) u) v))) (.lit 0)) (.lit 0)

/-! ### Strings -/

/-- The number whose first `m` digits are digit `i` of `h` where bit `i` of `σ` is set,
and of `g` otherwise. -/
def mixE (m σ g h : Ex) : Ex :=
  .sum vi m (times (pow256 (.var vi))
    (.ite (bitE σ (.var vi)) (digE g (.var vi)) (digE h (.var vi))))

/-- The anti-commutative indicator `u_{gh}(x, y)`. -/
def antiE (g h x y : Ex) : Ex :=
  ifEq x g (ifEq y h (.lit 1) (.ite (iv2 x h y g) (.lit 0) negOne))
    (.ite (iv2 x h y g) (.lit 0) negOne)

/-- The factor of the swap term on the side of `x = ab`, `y = cd`. -/
def wtLE (m S g h x y : Ex) : Ex :=
  .prod vi m (.ite (bitE S (.var vi))
    (antiE (digE g (.var vi)) (digE h (.var vi)) (digE x (.var vi)) (digE y (.var vi)))
    (iv2 (digE x (.var vi)) (digE g (.var vi)) (digE y (.var vi)) (digE h (.var vi))))

/-- The factor of the swap term on the side of `x = a'b'`, `y = c'd'`. -/
def wtRE (m S g h x y : Ex) : Ex :=
  .prod vi m (.ite (bitE S (.var vi))
    (antiE (digE g (.var vi)) (digE h (.var vi)) (digE x (.var vi)) (digE y (.var vi)))
    (iv2 (digE x (.var vi)) (digE h (.var vi)) (digE y (.var vi)) (digE g (.var vi))))

/-! ### The factored evaluation -/

/-- `{a, b, c, d}` is a 4-clique and `ae, be ∈ E(G)`. -/
def UE (a b c d e : Ex) : Ex :=
  times (times (times (times (times (times (times (adj a b) (adj a c)) (adj a d)) (adj b c))
    (adj b d)) (adj c d)) (adj a e)) (adj b e)

/-- The number of indices outside `S` at which `g_i < h_i` fails. -/
def admFailE : Ex :=
  .sum vi (.var vL) (.ite (bitE (.var vS) (.var vi))
    (ifLt (digE (.var vg) (.var vi)) (digE (.var vh) (.var vi)) (.lit 0) (.lit 1)) (.lit 0))

def LsumE : Ex :=
  .sum vσ (pow2 (.var vL)) (.ite (.bin .and (.var vσ) (.var vS))
    (.lett vx (mixE (.var vL) (.var vσ) (.var vg) (.var vh))
      (.lett vy (mixE (.var vL) (.var vσ) (.var vh) (.var vg))
        (times (UE (modE (.var vx) (.var vN)) (divE (.var vx) (.var vN))
            (modE (.var vy) (.var vN)) (divE (.var vy) (.var vN)) (.var ve))
          (wtLE (.var vL) (.var vS) (.var vg) (.var vh) (.var vx) (.var vy)))))
    (.lit 0))

/-- One of the two inner sums of `R`, divE the digits of one vertex pair. -/
def halfE (S g h : Ex) : Ex :=
  .sum vτ (pow2 (.var vt)) (.ite (.bin .and (.var vτ) S)
    (.lett vx (mixE (.var vt) (plus S (.var vτ)) g h)
      (.lett vy (mixE (.var vt) (plus S (.var vτ)) h g)
        (times (times (times (adj (.var vx) (.var vf)) (adj (.var vy) (.var ve)))
            (adj (.var vy) (.var vf)))
          (wtRE (.var vt) S g h (.var vx) (.var vy)))))
    (.lit 0))

def RsumE : Ex :=
  .sum vf (.var vN) (times (times (adj (.var ve) (.var vf))
      (halfE (.var vS) (.var vg) (.var vh)))
    (halfE (divE (.var vS) (pow2 (.var vt))) (divE (.var vg) (.var vN)) (divE (.var vh) (.var vN))))

def factoredE : Ex :=
  .sum ve (.var vN) (.sum vg (times (.var vN) (.var vN)) (.sum vh (times (.var vN) (.var vN))
    (.ite admFailE (times LsumE RsumE) (.lit 0))))

/-! ### The direct evaluation -/

/-- The number of indices in `S` at which `s` and `w'` disagree. -/
def agreeFailE : Ex :=
  .sum vi (.var vL) (.ite (bitE (.var vS) (.var vi)) (.lit 0)
    (ifEq (digE (.var vs) (.var vi)) (digE (.var vw') (.var vi)) (.lit 0) (.lit 1)))

/-- The radix of index `i` in the enumeration of the support. -/
def radixE (i : Ex) : Ex :=
  .ite (bitE (.var vS) i)
    (ifEq (digE (.var vs) i) (digE (.var vw') i) (.lit 255) (.lit 1)) (.lit 256)

/-- Digit `i` of `z` in the mixed radix. -/
def zdigE (i : Ex) : Ex :=
  modE (divE (.var vz) (.prod vj i (radixE (.var vj)))) (radixE i)

/-- The value `zdig` or `zdig + 1`, skipping digit `i` of `s`. -/
def skipE (i : Ex) : Ex :=
  ifLt (zdigE i) (digE (.var vs) i) (zdigE i) (plus (zdigE i) (.lit 1))

/-- Digit `i` of `w` in the enumerated pair. -/
def decWE (i : Ex) : Ex :=
  .ite (bitE (.var vS) i)
    (ifEq (digE (.var vs) i) (digE (.var vw') i) (skipE i) (digE (.var vw') i)) (zdigE i)

/-- Digit `i` of `s'` in the enumerated pair. -/
def decSE (i : Ex) : Ex :=
  .ite (bitE (.var vS) i)
    (ifEq (digE (.var vs) i) (digE (.var vw') i) (skipE i) (digE (.var vs) i)) (zdigE i)

/-- The swap term `K_S(s, w, s', w')`. -/
def KNE : Ex :=
  .prod vi (.var vL) (.ite (bitE (.var vS) (.var vi))
    (.ite (iv2 (digE (.var vs) (.var vi)) (digE (.var vs') (.var vi))
        (digE (.var vw) (.var vi)) (digE (.var vw') (.var vi)))
      (.ite (iv2 (digE (.var vs) (.var vi)) (digE (.var vw') (.var vi))
          (digE (.var vw) (.var vi)) (digE (.var vs') (.var vi))) (.lit 0) negOne)
      (.ite (iv2 (digE (.var vs) (.var vi)) (digE (.var vw') (.var vi))
          (digE (.var vw) (.var vi)) (digE (.var vs') (.var vi))) (.lit 1) (.lit 0)))
    (iv2 (digE (.var vs) (.var vi)) (digE (.var vw') (.var vi))
      (digE (.var vw) (.var vi)) (digE (.var vs') (.var vi))))

def C4E (a b c d : Ex) : Ex :=
  times (times (times (times (times (adj a b) (adj a c)) (adj a d)) (adj b c)) (adj b d)) (adj c d)

def firstE : Ex :=
  .sum vz (.prod vi (.var vL) (radixE (.var vi)))
    (.lett vw (.sum vk (.var vL) (times (pow256 (.var vk)) (decWE (.var vk))))
      (.lett vs' (.sum vk (.var vL) (times (pow256 (.var vk)) (decSE (.var vk))))
        (times (times (times KNE
          (C4E (.var va) (.var vb) (modE (.var vw) (.var vN)) (divE (.var vw) (.var vN))))
          (adj (modE (.var vs') (.var vN)) (.var vf)))
          (adj (divE (.var vs') (.var vN)) (.var vf)))))

def secondE : Ex :=
  .sum ve (.var vN) (times (times (times (times (times (times
    (adj (.var va) (.var ve)) (adj (.var vb) (.var ve))) (adj (.var vc) (.var ve)))
    (adj (.var vd) (.var ve))) (adj (.var vc) (.var vf))) (adj (.var vd) (.var vf)))
    (adj (.var ve) (.var vf)))

def directE : Ex :=
  .sum va (.var vN) (.sum vb (.var vN) (.sum vc (.var vN) (.sum vd (.var vN) (.sum vf (.var vN)
    (.lett vs (plus (.var va) (times (.var vN) (.var vb)))
      (.lett vw' (plus (.var vc) (times (.var vN) (.var vd)))
        (.ite agreeFailE (times firstE secondE) (.lit 0))))))))

/-! ### The program -/

/-- `|S|`. -/
def popE : Ex := .sum vi (.var vL) (bitE (.var vS) (.var vi))

/-- `⌈log_256 n⌉`, as the number of `j < n` with `256 ^ j ≤ n - 1`. -/
def clogE : Ex :=
  .sum vj (.var vn) (.ite (divE (minus (.var vn) (.lit 1)) (pow256 (.var vj))) (.lit 0) (.lit 1))

/-- The main part: `∑_S Z_S / 6!`, each `Z_S` by the faster of the two evaluations. -/
def mainE : Ex :=
  divE
    (.sum vS (pow2 (.var vL))
      (.ite (minus (times (.lit 9) popE) (.var vt)) factoredE directE))
    (.lit 720)

/-- The whole program. -/
def prog : Ex :=
  .lett vn (.inp (.lit 0))
  (.lett vt0 clogE
  (.lett vt (.ite (.var vt0) (.lit 1) (.var vt0))
  (.lett vN (pow256 (.var vt))
  (.lett vL (times (.lit 2) (.var vt))
  mainE))))

end Lax158776Proofs.Prog
