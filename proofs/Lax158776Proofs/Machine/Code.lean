import Lax808846.Ram
import Mathlib.Tactic

/-!
Structured code over the word RAM.

The atoms of this language are the machine's own straight-line instructions,
so an atom means exactly what the machine does; the only thing the compiler
contributes is control flow, lowered to `jzero` and `jump`. The cost of a run
is the exact number of executed machine instructions.
-/

namespace Lax158776Proofs.Machine

open Lax808846.Ram

/-- The straight-line instructions: those whose effect always advances the program
counter by one and never halts. -/
def IsPlain : Instr → Prop
  | .set .. | .load .. | .store .. | .add .. | .sub .. | .mul .. | .div .. | .and ..
  | .shiftl .. | .not .. | .inputLength .. | .inputLoad .. | .write .. => True
  | .jump .. | .jzero .. | .jeof .. | .halt | .read .. => False

/-- Structured code: plain instructions, sequencing, a test of a cell for zero, and a
loop running while a cell is nonzero. -/
inductive Code
  | atom (i : Instr)
  | seq (c d : Code)
  | ifz (a : ℕ) (c d : Code)
  | loop (a : ℕ) (c : Code)

namespace Code

/-- The number of machine instructions the code compiles to. -/
def len : Code → ℕ
  | atom _ => 1
  | seq c d => c.len + d.len
  | ifz _ c d => d.len + c.len + 2
  | loop _ c => c.len + 2

/-- The machine instructions of the code, placed at address `b`. `ifz a c d` tests
cell `a`, falls through to `d`, and jumps over `c` afterwards. -/
def compile : Code → ℕ → Program
  | atom i, _ => [i]
  | seq c d, b => c.compile b ++ d.compile (b + c.len)
  | ifz a c d, b =>
      [Instr.jzero a (b + d.len + 2)] ++ d.compile (b + 1) ++
        [Instr.jump (b + d.len + 2 + c.len)] ++ c.compile (b + d.len + 2)
  | loop a c, b => [Instr.jzero a (b + c.len + 2)] ++ c.compile (b + 1) ++ [Instr.jump b]

theorem length_compile (c : Code) (b : ℕ) : (c.compile b).length = c.len := by
  induction c generalizing b with
  | atom i => rfl
  | seq c d ihc ihd => simp [compile, len, ihc, ihd]
  | ifz a c d ihc ihd => simp [compile, len, ihc, ihd]; omega
  | loop a c ih => simp [compile, len, ih]

/-- Every atom of the code is a plain instruction. -/
def Plain : Code → Prop
  | atom i => IsPlain i
  | seq c d => c.Plain ∧ d.Plain
  | ifz _ c d => c.Plain ∧ d.Plain
  | loop _ c => c.Plain

end Code

/-- `Exec w c s s' k`: at word length `w`, the code `c` runs from `s` to `s'` executing
exactly `k` machine instructions. The program counter is not part of the code's
meaning: it is carried along unchanged. -/
inductive Exec (w : ℕ) : Code → State → State → ℕ → Prop
  | atom {i : Instr} {s s₁ : State} (hi : IsPlain i) (h : i.effect w s = some s₁) :
      Exec w (.atom i) s { s₁ with pc := s.pc } 1
  | seq {c d : Code} {s s₁ s₂ : State} {k₁ k₂ : ℕ} :
      Exec w c s s₁ k₁ → Exec w d s₁ s₂ k₂ → Exec w (.seq c d) s s₂ (k₁ + k₂)
  | ifz_zero {a : ℕ} {c d : Code} {s s' : State} {k : ℕ} (h0 : s.mem (a % 2 ^ w) = 0) :
      Exec w c s s' k → Exec w (.ifz a c d) s s' (k + 1)
  | ifz_ne {a : ℕ} {c d : Code} {s s' : State} {k : ℕ} (h0 : s.mem (a % 2 ^ w) ≠ 0) :
      Exec w d s s' k → Exec w (.ifz a c d) s s' (k + 2)
  | loop_exit {a : ℕ} {c : Code} {s : State} (h0 : s.mem (a % 2 ^ w) = 0) :
      Exec w (.loop a c) s s 1
  | loop_iter {a : ℕ} {c : Code} {s s₁ s₂ : State} {k₁ k₂ : ℕ}
      (h0 : s.mem (a % 2 ^ w) ≠ 0) :
      Exec w c s s₁ k₁ → Exec w (.loop a c) s₁ s₂ k₂ → Exec w (.loop a c) s s₂ (k₁ + 2 + k₂)

/-! ### Running the machine -/

theorem run_add (w : ℕ) (p : Program) (k₁ k₂ : ℕ) (s : State) :
    run w p (k₁ + k₂) s = (run w p k₁ s).bind (run w p k₂) := by
  induction k₁ generalizing s with
  | zero => simp [run]
  | succ k ih =>
    rw [show k + 1 + k₂ = (k + k₂) + 1 by omega]
    simp only [run]
    cases step w p s with
    | none => rfl
    | some s₁ => simpa using ih s₁

theorem run_one (w : ℕ) (p : Program) (s : State) : run w p 1 s = step w p s := by
  simp [run]

/-- The code `c` sits at address `b` of the program `p`. -/
def Placed (p : Program) (c : Code) (b : ℕ) : Prop :=
  ∃ pre post : Program, pre.length = b ∧ p = pre ++ c.compile b ++ post

/-- Split a placement at a point inside a block of instructions. -/
theorem placed_split {p : Program} {b : ℕ} {X Y : Program}
    (h : ∃ pre post : Program, pre.length = b ∧ p = pre ++ (X ++ Y) ++ post) :
    (∃ pre post : Program, pre.length = b ∧ p = pre ++ X ++ post) ∧
      ∃ pre post : Program, pre.length = b + X.length ∧ p = pre ++ Y ++ post := by
  obtain ⟨pre, post, hl, rfl⟩ := h
  exact ⟨⟨pre, Y ++ post, hl, by simp⟩, ⟨pre ++ X, post, by simp [hl], by simp⟩⟩

theorem placed_fetch {p : Program} {b : ℕ} {i : Instr}
    (h : ∃ pre post : Program, pre.length = b ∧ p = pre ++ [i] ++ post) : p[b]? = some i := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp

theorem Placed.left {p : Program} {c d : Code} {b : ℕ} (h : Placed p (.seq c d) b) :
    Placed p c b := (placed_split h).1

theorem Placed.right {p : Program} {c d : Code} {b : ℕ} (h : Placed p (.seq c d) b) :
    Placed p d (b + c.len) := by
  have := (placed_split h).2
  rwa [Code.length_compile] at this

theorem Placed.ifz_test {p : Program} {a : ℕ} {c d : Code} {b : ℕ} (h : Placed p (.ifz a c d) b) :
    p[b]? = some (.jzero a (b + d.len + 2)) := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp [Code.compile]

theorem Placed.ifz_rest {p : Program} {a : ℕ} {c d : Code} {b : ℕ} (h : Placed p (.ifz a c d) b) :
    ∃ pre post : Program, pre.length = b + 1 ∧
      p = pre ++ (d.compile (b + 1) ++ ([Instr.jump (b + d.len + 2 + c.len)] ++
        c.compile (b + d.len + 2))) ++ post := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ [Instr.jzero a (pre.length + d.len + 2)], post, by simp, by simp [Code.compile]⟩

theorem Placed.ifz_else {p : Program} {a : ℕ} {c d : Code} {b : ℕ} (h : Placed p (.ifz a c d) b) :
    Placed p d (b + 1) := (placed_split h.ifz_rest).1

theorem Placed.ifz_jump {p : Program} {a : ℕ} {c d : Code} {b : ℕ} (h : Placed p (.ifz a c d) b) :
    p[b + 1 + d.len]? = some (.jump (b + d.len + 2 + c.len)) := by
  have := (placed_split (placed_split h.ifz_rest).2).1
  rw [Code.length_compile] at this
  exact placed_fetch this

theorem Placed.ifz_then {p : Program} {a : ℕ} {c d : Code} {b : ℕ} (h : Placed p (.ifz a c d) b) :
    Placed p c (b + d.len + 2) := by
  have := (placed_split (placed_split h.ifz_rest).2).2
  rw [Code.length_compile] at this
  obtain ⟨pre, post, hl, hp⟩ := this
  exact ⟨pre, post, by simp at hl; omega, hp⟩

theorem Placed.loop_test {p : Program} {a : ℕ} {c : Code} {b : ℕ} (h : Placed p (.loop a c) b) :
    p[b]? = some (.jzero a (b + c.len + 2)) := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp [Code.compile]

theorem Placed.loop_rest {p : Program} {a : ℕ} {c : Code} {b : ℕ} (h : Placed p (.loop a c) b) :
    ∃ pre post : Program, pre.length = b + 1 ∧
      p = pre ++ (c.compile (b + 1) ++ [Instr.jump b]) ++ post := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ [Instr.jzero a (pre.length + c.len + 2)], post, by simp, by simp [Code.compile]⟩

theorem Placed.loop_body {p : Program} {a : ℕ} {c : Code} {b : ℕ} (h : Placed p (.loop a c) b) :
    Placed p c (b + 1) := (placed_split h.loop_rest).1

theorem Placed.loop_jump {p : Program} {a : ℕ} {c : Code} {b : ℕ} (h : Placed p (.loop a c) b) :
    p[b + 1 + c.len]? = some (.jump b) := by
  have := (placed_split h.loop_rest).2
  rw [Code.length_compile] at this
  exact placed_fetch this

/-- A plain instruction does not look at the program counter, and advances it by one. -/
theorem effect_setPc {w : ℕ} {i : Instr} (hi : IsPlain i) (s : State) (n : ℕ) :
    i.effect w { s with pc := n } = (i.effect w s).map fun s₁ => { s₁ with pc := n + 1 } := by
  cases i <;> simp_all [IsPlain, Instr.effect]

theorem run_jzero_ne {w : ℕ} {p : Program} {s : State} {b a l : ℕ}
    (hb : p[b]? = some (.jzero a l)) (h0 : s.mem (a % 2 ^ w) ≠ 0) :
    run w p 1 { s with pc := b } = some { s with pc := b + 1 } := by
  rw [run_one, step, hb]; simp [Instr.effect, h0]

theorem run_jzero_zero {w : ℕ} {p : Program} {s : State} {b a l : ℕ}
    (hb : p[b]? = some (.jzero a l)) (h0 : s.mem (a % 2 ^ w) = 0) :
    run w p 1 { s with pc := b } = some { s with pc := l } := by
  rw [run_one, step, hb]; simp [Instr.effect, h0]

theorem run_jump {w : ℕ} {p : Program} {s : State} {b l : ℕ}
    (hb : p[b]? = some (.jump l)) :
    run w p 1 { s with pc := b } = some { s with pc := l } := by
  rw [run_one, step, hb]; simp [Instr.effect]

/-- **Simulation.** A run of placed code is a run of the machine of the same length,
ending just after the code. -/
theorem Exec.run {w : ℕ} {c : Code} {s s' : State} {k : ℕ} (h : Exec w c s s' k)
    {p : Program} {b : ℕ} (hp : Placed p c b) :
    run w p k { s with pc := b } = some { s' with pc := b + c.len } := by
  induction h generalizing b with
  | @atom i s s₁ hi he =>
    have hb : p[b]? = some i := by
      obtain ⟨pre, post, rfl, rfl⟩ := hp
      simp [Code.compile]
    rw [run_one, step, hb, Option.bind_some, effect_setPc hi, he]
    rfl
  | seq _ _ ih₁ ih₂ =>
    rw [run_add, ih₁ hp.left, Option.bind_some]
    have := ih₂ hp.right
    simp only [Code.len, ← add_assoc]
    simpa using this
  | @ifz_zero a c d s s' k h0 _ ih =>
    rw [add_comm, run_add, run_jzero_zero hp.ifz_test h0, Option.bind_some, ih hp.ifz_then]
    simp only [Code.len]; congr 2; omega
  | @ifz_ne a c d s s' k h0 _ ih =>
    rw [show k + 2 = 1 + (k + 1) by omega, run_add, run_jzero_ne hp.ifz_test h0,
      Option.bind_some, run_add, ih hp.ifz_else, Option.bind_some]
    have := run_jump (w := w) (s := s') hp.ifz_jump
    simp only [Code.len] at this ⊢
    simp only [this]; congr 2; omega
  | @loop_exit a c s h0 =>
    rw [run_jzero_zero hp.loop_test h0]
    simp only [Code.len, add_assoc]
  | @loop_iter a c s s₁ s₂ k₁ k₂ h0 _ _ ih₁ ih₂ =>
    rw [show k₁ + 2 + k₂ = 1 + (k₁ + (1 + k₂)) by omega, run_add, run_jzero_ne hp.loop_test h0,
      Option.bind_some, run_add, ih₁ hp.loop_body, Option.bind_some, run_add]
    have := run_jump (w := w) (s := s₁) hp.loop_jump
    simp only [this, Option.bind_some]
    exact ih₂ hp

end Lax158776Proofs.Machine
