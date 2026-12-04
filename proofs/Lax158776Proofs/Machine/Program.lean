import Lax158776Proofs.Machine.Code
import Lax158776.MemoryBound

/-!
Whole programs: compiled code followed by `halt`, the time and the memory it uses.

Memory is controlled syntactically. An instruction writes only to the cell its
first operand names, except `store`, which writes indirectly; code without `store`
whose named destinations all lie below `K` keeps every cell from `K` on at zero.
-/

namespace Lax158776Proofs.Machine

open Lax808846.Ram Lax158776.MemoryBound

/-- The machine program of a piece of code: the code, then `halt`. -/
def program (c : Code) : Program := c.compile 0 ++ [.halt]

theorem placed_program (c : Code) : Placed (program c) c 0 :=
  ⟨[], [.halt], rfl, by simp [program]⟩

/-- A complete run of the code is a terminating run of its program, one step longer. -/
theorem Exec.runsTo {w : ℕ} {c : Code} {x : List ℕ} {s' : State} {k : ℕ}
    (h : Exec w c (initState x) s' k) : RunsTo w (program c) x s'.out (k + 1) := by
  have hr := h.run (placed_program c)
  refine ⟨k, { s' with pc := c.len }, by simpa [initState] using hr, ?_, rfl, ?_⟩
  · simp [step, program, Code.length_compile, Instr.effect]
  · simp [terminalCost, program, Code.length_compile]

/-- The instruction writes, if at all, only to a directly named cell below `K`. -/
def WritesBelow (K : ℕ) : Instr → Prop
  | .set a _ | .load a _ | .add a _ _ | .sub a _ _ | .mul a _ _ | .div a _ _
  | .and a _ _ | .shiftl a _ _ | .not a _ | .inputLength a | .inputLoad a _ | .read a => a < K
  | .store _ _ => False
  | .jump _ | .jzero _ _ | .jeof _ | .halt | .write _ => True

theorem setCell_high {w K a b : ℕ} {m : ℕ → ℕ} {v : ℕ} (ha : a < K) (hb : K ≤ b) :
    setCell w m a v b = m b := by
  have : a % 2 ^ w < K := lt_of_le_of_lt (Nat.mod_le _ _) ha
  simp [setCell, show b ≠ a % 2 ^ w by omega]

theorem effect_high {w K : ℕ} {i : Instr} (hi : WritesBelow K i) {s s' : State}
    (h : i.effect w s = some s') (hs : ∀ b ≥ K, s.mem b = 0) : ∀ b ≥ K, s'.mem b = 0 := by
  intro b hb
  cases i <;> simp only [WritesBelow] at hi <;> simp only [Instr.effect] at h
  all_goals first
    | (obtain rfl := Option.some.inj h; first | exact hs b hb | (simp only []; rw [setCell_high hi hb]; exact hs b hb))
    | skip
  all_goals first
    | (simp at h; done)
    | (rw [Option.map_eq_some_iff] at h
       obtain ⟨v, -, rfl⟩ := h
       simp only []
       rw [setCell_high hi hb]; exact hs b hb)

/-- **Memory bound.** If every instruction of the program writes only to directly named
cells below `K`, cells from `K` on stay zero. -/
theorem usesAtMostCells_of_writesBelow {w K : ℕ} {p : Program} (x : List ℕ)
    (hp : ∀ i ∈ p, WritesBelow K i) : UsesAtMostCells w p x K := by
  suffices ∀ (k : ℕ) (s s' : State), (∀ b ≥ K, s.mem b = 0) → run w p k s = some s' →
      ∀ b ≥ K, s'.mem b = 0 from fun k s h => this k _ s (fun _ _ => rfl) h
  intro k
  induction k with
  | zero => intro s s' hs h; simp [run] at h; subst h; exact hs
  | succ k ih =>
    intro s s' hs h
    simp only [run] at h
    cases hst : step w p s with
    | none => simp [hst] at h
    | some s₁ =>
      rw [hst, Option.bind_some] at h
      refine ih s₁ s' ?_ h
      simp only [step] at hst
      cases hi : p[s.pc]? with
      | none => simp [hi] at hst
      | some i =>
        rw [hi, Option.bind_some] at hst
        exact effect_high (hp i (List.mem_of_getElem? hi)) hst hs

/-- Every atom of the code writes only to directly named cells below `K`. -/
def Code.SafeBelow (K : ℕ) : Code → Prop
  | .atom i => Machine.WritesBelow K i
  | .seq c d => c.SafeBelow K ∧ d.SafeBelow K
  | .ifz _ c d => c.SafeBelow K ∧ d.SafeBelow K
  | .loop _ c => c.SafeBelow K

theorem Code.writesBelow_compile {K : ℕ} {c : Code} (hc : c.SafeBelow K) (b : ℕ) :
    ∀ i ∈ c.compile b, Machine.WritesBelow K i := by
  induction c generalizing b with
  | atom i => simpa [Code.compile, Code.SafeBelow] using hc
  | seq c d ihc ihd =>
    intro i hi
    simp only [Code.compile, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ihc hc.1 b i hi
    · exact ihd hc.2 _ i hi
  | ifz a c d ihc ihd =>
    intro i hi
    simp only [Code.compile, List.mem_append, List.mem_singleton] at hi
    rcases hi with ((rfl | hi) | rfl) | hi
    · trivial
    · exact ihd hc.2 _ i hi
    · trivial
    · exact ihc hc.1 _ i hi
  | loop a c ih =>
    intro i hi
    simp only [Code.compile, List.mem_append, List.mem_singleton] at hi
    rcases hi with (rfl | hi) | rfl
    · trivial
    · exact ih hc _ i hi
    · trivial

theorem usesAtMostCells_program {w K : ℕ} {c : Code} (hc : c.SafeBelow K) (x : List ℕ) :
    UsesAtMostCells w (program c) x K := by
  apply usesAtMostCells_of_writesBelow
  intro i hi
  simp only [program, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact Code.writesBelow_compile hc 0 i hi
  · trivial

end Lax158776Proofs.Machine
