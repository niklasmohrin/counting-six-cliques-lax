import Lax158776Proofs.Machine.ExSpec

/-!
Whole programs from expressions: evaluate the expression into cell `1`, write it to
the output, halt. The program's time is bounded by the cost of the expression, and it
uses the cells below `1 + height`.
-/

namespace Lax158776Proofs.Machine

open Lax808846.Ram Lax158776.MemoryBound

theorem Ex.safe_compile (e : Ex) :
    ∀ (ρc : ℕ → ℕ) (sp K : ℕ), sp + e.height ≤ K → (e.compile ρc sp).SafeBelow K := by
  induction e with
  | lit n => intro ρc sp K hh; simp only [Ex.height] at hh; simp [Ex.compile, Code.SafeBelow, WritesBelow]; omega
  | var y => intro ρc sp K hh; simp only [Ex.height] at hh; simp [Ex.compile, Code.SafeBelow, WritesBelow]; omega
  | bin op a b iha ihb =>
    intro ρc sp K hh; simp only [Ex.height] at hh
    have := le_max_left a.height (b.height + 1); have := le_max_right a.height (b.height + 1)
    refine ⟨iha _ _ _ (by omega), ihb _ _ _ (by omega), ?_⟩
    cases op <;> simp [Op.instr, Code.SafeBelow, WritesBelow] <;> omega
  | inp a iha =>
    intro ρc sp K hh; simp only [Ex.height] at hh
    have := Ex.height_pos a
    exact ⟨iha _ _ _ hh, by simp [Code.SafeBelow, WritesBelow]; omega⟩
  | not a iha =>
    intro ρc sp K hh; simp only [Ex.height] at hh
    have := Ex.height_pos a
    exact ⟨iha _ _ _ hh, by simp [Code.SafeBelow, WritesBelow]; omega⟩
  | ite c a b ihc iha ihb =>
    intro ρc sp K hh; simp only [Ex.height] at hh
    have := le_max_left c.height (max a.height b.height)
    have := le_max_right c.height (max a.height b.height)
    have := le_max_left a.height b.height; have := le_max_right a.height b.height
    exact ⟨ihc _ _ _ (by omega), iha _ _ _ (by omega), ihb _ _ _ (by omega)⟩
  | lett y a b iha ihb =>
    intro ρc sp K hh; simp only [Ex.height] at hh
    have := le_max_left a.height (b.height + 1); have := le_max_right a.height (b.height + 1)
    exact ⟨iha _ _ _ (by omega), ihb _ _ _ (by omega), by simp [Code.SafeBelow, WritesBelow]; omega⟩
  | sum y n b ihn ihb =>
    intro ρc sp K hh; simp only [Ex.height] at hh
    have := le_max_left (n.height + 1) (b.height + 4); have := le_max_right (n.height + 1) (b.height + 4)
    have := Ex.height_pos b
    refine ⟨ihn _ _ _ (by omega), ?_, ?_, ?_, ihb _ _ _ (by omega), ?_⟩ <;>
      simp [Op.instr, Code.SafeBelow, WritesBelow] <;> omega
  | prod y n b ihn ihb =>
    intro ρc sp K hh; simp only [Ex.height] at hh
    have := le_max_left (n.height + 1) (b.height + 4); have := le_max_right (n.height + 1) (b.height + 4)
    have := Ex.height_pos b
    refine ⟨ihn _ _ _ (by omega), ?_, ?_, ?_, ihb _ _ _ (by omega), ?_⟩ <;>
      simp [Op.instr, Code.SafeBelow, WritesBelow] <;> omega

/-- The code of an expression program: evaluate into cell `1` and write it out. -/
def Ex.code (e : Ex) : Code := .seq (e.compile (fun _ => 0) 1) (.atom (.write 1))

/-- **Expression programs.** At a word length with `2 + height` cells, the program of `e`
outputs the value of `e` within `cost + 2` steps, and keeps every cell from `1 + height`
on at zero. -/
theorem Ex.program_spec {w : ℕ} (e : Ex) (hw : 2 + e.height ≤ 2 ^ w) (x : List ℕ) :
    (∃ t ≤ e.cost w x (fun _ => 0) + 2,
      RunsTo w (program e.code) x [e.eval w x (fun _ => 0)] t) ∧
    UsesAtMostCells w (program e.code) x (1 + e.height) := by
  have hpos := Ex.height_pos e
  have hsafe : (Ex.code e).SafeBelow (1 + e.height) :=
    ⟨Ex.safe_compile e _ 1 _ le_rfl, trivial⟩
  refine ⟨?_, usesAtMostCells_program hsafe x⟩
  obtain ⟨s₁, k₁, ex₁, hk₁, r₁⟩ := Ex.compile_spec (w := w) (K := 1 + e.height) (by omega) x e
    (fun _ => 0) (fun _ => 0) 1 (initState x) le_rfl le_rfl (fun _ => by omega)
    (fun _ => rfl) (fun _ => Nat.pos_of_ne_zero (by positivity)) rfl rfl
  have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
  have ex₂ : Exec w (.atom (.write 1)) s₁ { s₁ with out := s₁.out ++ [s₁.mem 1 % 2 ^ w] } 1 := by
    have := Exec.atom (w := w) (i := .write 1) (s := s₁) trivial rfl
    simpa [Instr.effect, h1] using this
  have hv := Ex.eval_lt (w := w) x e (fun _ => 0) (fun _ => Nat.pos_of_ne_zero (by positivity))
  refine ⟨k₁ + 1 + 1, by omega, ?_⟩
  have := (Exec.seq ex₁ ex₂).runsTo
  simpa [Ex.code, r₁.out, r₁.val, Nat.mod_eq_of_lt hv, initState] using this

end Lax158776Proofs.Machine
