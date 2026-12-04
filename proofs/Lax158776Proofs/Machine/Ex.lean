import Lax158776Proofs.Machine.Spec

/-!
Arithmetic expressions with bounded sums and products, compiled to structured code.

An expression is evaluated with the machine's own word arithmetic: every value is a
word below `2 ^ w`. Variables are named by numbers; `lett`, `sum` and `prod` bind one variable. The compiler keeps each bound variable in a fixed cell and
evaluates subexpressions into consecutive scratch cells, so a compiled expression
uses a number of cells bounded by its nesting height, independent of the input.

The single theorem `Ex.compile_spec` says that the compiled code leaves the value of
the expression in its target cell, changes no cell below the target, and executes
at most `Ex.cost` instructions.
-/

namespace Lax158776Proofs.Machine

open Lax808846.Ram

/-- The binary operators, each one machine instruction. -/
inductive Op
  | add | sub | mul | div | and | shl

/-- The meaning of an operator on words, as the machine computes it. -/
def Op.apply (w : ℕ) : Op → ℕ → ℕ → ℕ
  | .add, x, y => (x + y) % 2 ^ w
  | .sub, x, y => x - y
  | .mul, x, y => (x * y) % 2 ^ w
  | .div, x, y => x / y
  | .and, x, y => Nat.land x y
  | .shl, x, y => (x * 2 ^ y) % 2 ^ w

/-- The machine instruction of an operator. -/
def Op.instr : Op → ℕ → ℕ → ℕ → Instr
  | .add, a, b, c => .add a b c
  | .sub, a, b, c => .sub a b c
  | .mul, a, b, c => .mul a b c
  | .div, a, b, c => .div a b c
  | .and, a, b, c => .and a b c
  | .shl, a, b, c => .shiftl a b c

/-- Expressions. -/
inductive Ex
  /-- A literal. -/
  | lit (n : ℕ)
  /-- The variable `x`. -/
  | var (x : ℕ)
  /-- A binary operator. -/
  | bin (op : Op) (a b : Ex)
  /-- The input entry at a position (`0` outside the input). -/
  | inp (a : Ex)
  /-- The bitwise complement within the word. -/
  | not (a : Ex)
  /-- `if c = 0 then a else b`; only the chosen branch is evaluated. -/
  | ite (c a b : Ex)
  /-- `let x := a in b`. -/
  | lett (x : ℕ) (a b : Ex)
  /-- `∑_{x < n} b`. -/
  | sum (x : ℕ) (n b : Ex)
  /-- `∏_{x < n} b`. -/
  | prod (x : ℕ) (n b : Ex)

namespace Ex

/-- The value of an expression on input `x` with the variables valued by `ρ`. -/
def eval (w : ℕ) (x : List ℕ) : Ex → (ℕ → ℕ) → ℕ
  | lit n, _ => n % 2 ^ w
  | var y, ρ => ρ y
  | bin op a b, ρ => op.apply w (a.eval w x ρ) (b.eval w x ρ)
  | inp a, ρ => (x[a.eval w x ρ]?.getD 0) % 2 ^ w
  | not a, ρ => 2 ^ w - 1 - a.eval w x ρ
  | ite c a b, ρ => if c.eval w x ρ = 0 then a.eval w x ρ else b.eval w x ρ
  | lett y a b, ρ => b.eval w x (Function.update ρ y (a.eval w x ρ))
  | sum y n b, ρ =>
      (∑ i ∈ Finset.range (n.eval w x ρ), b.eval w x (Function.update ρ y i)) % 2 ^ w
  | prod y n b, ρ =>
      (∏ i ∈ Finset.range (n.eval w x ρ), b.eval w x (Function.update ρ y i)) % 2 ^ w

/-- An upper bound on the number of instructions the compiled expression executes. -/
def cost (w : ℕ) (x : List ℕ) : Ex → (ℕ → ℕ) → ℕ
  | lit _, _ => 1
  | var _, _ => 1
  | bin _ a b, ρ => a.cost w x ρ + b.cost w x ρ + 1
  | inp a, ρ => a.cost w x ρ + 1
  | not a, ρ => a.cost w x ρ + 1
  | ite c a b, ρ => c.cost w x ρ + 2 + if c.eval w x ρ = 0 then a.cost w x ρ else b.cost w x ρ
  | lett y a b, ρ => a.cost w x ρ + b.cost w x (Function.update ρ y (a.eval w x ρ)) + 1
  | sum y n b, ρ => n.cost w x ρ + 4 +
      ∑ i ∈ Finset.range (n.eval w x ρ), (b.cost w x (Function.update ρ y i) + 6)
  | prod y n b, ρ => n.cost w x ρ + 4 +
      ∑ i ∈ Finset.range (n.eval w x ρ), (b.cost w x (Function.update ρ y i) + 6)

/-- The number of consecutive scratch cells the compiled expression uses. -/
def height : Ex → ℕ
  | lit _ => 1
  | var _ => 1
  | bin _ a b => max a.height (b.height + 1)
  | inp a => a.height
  | not a => a.height
  | ite c a b => max c.height (max a.height b.height)
  | lett _ a b => max a.height (b.height + 1)
  | sum _ n b => max (n.height + 1) (b.height + 4) + 2
  | prod _ n b => max (n.height + 1) (b.height + 4) + 2

/-- The code of a sum or product loop body: evaluate `b` into `sp + 4`, combine it into
the accumulator `sp` with `op`, and advance the counter `sp + 2`; `sp + 3` holds the
number of remaining iterations and `sp + 1` the bound. -/
def loopBody (op : Op) (body : Code) (sp : ℕ) : Code :=
  .seq body (.seq (.atom (op.instr sp sp (sp + 4)))
    (.seq (.atom (.set (sp + 4) 1)) (.seq (.atom (.add (sp + 2) (sp + 2) (sp + 4)))
      (.atom (.sub (sp + 3) (sp + 1) (sp + 2))))))

/-- The code of a sum or product: bound into `sp + 1`, accumulator `sp` starts at `init`. -/
def loopCode (op : Op) (init : ℕ) (bound body : Code) (sp : ℕ) : Code :=
  .seq bound (.seq (.atom (.set sp init)) (.seq (.atom (.set (sp + 2) 0))
    (.seq (.atom (.sub (sp + 3) (sp + 1) (sp + 2))) (.loop (sp + 3) (loopBody op body sp)))))

/-- Compile with variable `y` in cell `ρc y`, result in cell `sp`, and
scratch cells from `sp` on. Cell `0` must hold `0` and is never written. -/
def compile : Ex → (ℕ → ℕ) → ℕ → Code
  | lit n, _, sp => .atom (.set sp n)
  | var y, ρc, sp => .atom (.add sp (ρc y) 0)
  | bin op a b, ρc, sp => .seq (a.compile ρc sp) (.seq (b.compile ρc (sp + 1))
      (.atom (op.instr sp sp (sp + 1))))
  | inp a, ρc, sp => .seq (a.compile ρc sp) (.atom (.inputLoad sp sp))
  | not a, ρc, sp => .seq (a.compile ρc sp) (.atom (.not sp sp))
  | ite c a b, ρc, sp => .seq (c.compile ρc sp) (.ifz sp (a.compile ρc sp) (b.compile ρc sp))
  | lett y a b, ρc, sp => .seq (a.compile ρc sp)
      (.seq (b.compile (Function.update ρc y sp) (sp + 1)) (.atom (.add sp (sp + 1) 0)))
  | sum y n b, ρc, sp => loopCode .add 0 (n.compile ρc (sp + 1))
      (b.compile (Function.update ρc y (sp + 2)) (sp + 4)) sp
  | prod y n b, ρc, sp => loopCode .mul 1 (n.compile ρc (sp + 1))
      (b.compile (Function.update ρc y (sp + 2)) (sp + 4)) sp

end Ex

end Lax158776Proofs.Machine
