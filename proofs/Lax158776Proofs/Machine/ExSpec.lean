import Lax158776Proofs.Machine.Ex

/-!
Correctness of the expression compiler: the compiled code computes the value of the
expression into its target cell, leaves every cell below the target unchanged, and
executes at most `Ex.cost` instructions.
-/

namespace Lax158776Proofs.Machine

open Lax808846.Ram

/-! ### Single instructions -/

theorem setCell_same {w a : ℕ} (ha : a < 2 ^ w) (m : ℕ → ℕ) (v : ℕ) :
    setCell w m a v a = v % 2 ^ w := by
  simp [setCell, Nat.mod_eq_of_lt ha]

theorem setCell_other {w a b : ℕ} (ha : a < 2 ^ w) (m : ℕ → ℕ) (v : ℕ) (hb : b ≠ a) :
    setCell w m a v b = m b := by
  simp [setCell, Nat.mod_eq_of_lt ha, hb]

theorem setCell_mod (w a v : ℕ) (m : ℕ → ℕ) : setCell w m a (v % 2 ^ w) = setCell w m a v := by
  funext b; simp only [setCell, Nat.mod_mod]

/-- A plain instruction that writes `v` to cell `a`. -/
theorem exec_write {w : ℕ} {i : Instr} (hi : IsPlain i) {s : State} {a v : ℕ}
    (h : i.effect w s = some { s with pc := s.pc + 1, mem := setCell w s.mem a v }) :
    ∃ s', Exec w (.atom i) s s' 1 ∧ s'.mem = setCell w s.mem a v ∧ s'.input = s.input ∧
      s'.out = s.out :=
  ⟨_, .atom hi h, rfl, rfl, rfl⟩

theorem op_plain (op : Op) (a b c : ℕ) : IsPlain (op.instr a b c) := by
  cases op <;> trivial

theorem op_effect {w : ℕ} (op : Op) (a b c : ℕ) (s : State) (hb : b < 2 ^ w) (hc : c < 2 ^ w)
    (_hvb : s.mem b < 2 ^ w) (_hvc : s.mem c < 2 ^ w) :
    (op.instr a b c).effect w s =
      some { s with pc := s.pc + 1, mem := setCell w s.mem a (op.apply w (s.mem b) (s.mem c)) } := by
  have hb' : b % 2 ^ w = b := Nat.mod_eq_of_lt hb
  have hc' : c % 2 ^ w = c := Nat.mod_eq_of_lt hc
  cases op <;> simp only [Op.instr, Instr.effect, Op.apply, hb', hc', setCell_mod]

theorem Op.apply_lt {w : ℕ} (op : Op) {x y : ℕ} (hx : x < 2 ^ w) :
    op.apply w x y < 2 ^ w := by
  cases op <;> simp only [Op.apply]
  all_goals first
    | exact Nat.mod_lt _ (by positivity)
    | exact lt_of_le_of_lt (Nat.sub_le _ _) hx
    | exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
    | exact lt_of_le_of_lt Nat.and_le_left hx

namespace Ex

theorem upd_lt {B : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ y, ρ y < B) {v : ℕ} (hv : v < B) (x : ℕ) :
    ∀ y, Function.update ρ x v y < B := fun y => by
  by_cases h : y = x
  · subst h; simpa using hv
  · simpa [Function.update_of_ne h] using hρ y

theorem eval_lt {w : ℕ} (x : List ℕ) (e : Ex) :
    ∀ ρ : ℕ → ℕ, (∀ k, ρ k < 2 ^ w) → e.eval w x ρ < 2 ^ w := by
  induction e with
  | lit n => intro ρ _; exact Nat.mod_lt _ (by positivity)
  | var k => intro ρ hρ; exact hρ k
  | bin op a b iha _ => intro ρ hρ; exact op.apply_lt (iha ρ hρ)
  | inp a _ => intro ρ _; exact Nat.mod_lt _ (by positivity)
  | not a _ => intro ρ _; simp only [eval]; have := Nat.one_le_two_pow (n := w); omega
  | ite c a b _ iha ihb =>
    intro ρ hρ; simp only [eval]; split_ifs
    · exact iha ρ hρ
    · exact ihb ρ hρ
  | lett y a b iha ihb => intro ρ hρ; exact ihb _ (upd_lt hρ (iha ρ hρ) y)
  | sum y n b _ _ => intro ρ _; exact Nat.mod_lt _ (by positivity)
  | prod y n b _ _ => intro ρ _; exact Nat.mod_lt _ (by positivity)

end Ex

/-! ### The postcondition shared by all compiled expressions -/

/-- `s'` arises from `s` by writing `v` to `sp`, changing only cells from `sp` on. -/
structure Result (sp v : ℕ) (s s' : State) : Prop where
  val : s'.mem sp = v
  below : ∀ c < sp, s'.mem c = s.mem c
  input : s'.input = s.input
  out : s'.out = s.out

theorem Result.trans {sp sp' v v' : ℕ} {s s₁ s₂ : State} (h₁ : Result sp v s s₁)
    (h₂ : Result sp' v' s₁ s₂) (hsp : sp < sp') : Result sp v s s₂ where
  val := (h₂.below sp hsp).trans h₁.val
  below c hc := (h₂.below c (by omega)).trans (h₁.below c hc)
  input := h₂.input.trans h₁.input
  out := h₂.out.trans h₁.out

/-- A single write of `v` to `sp`. -/
theorem result_write {w sp v : ℕ} (hsp : sp < 2 ^ w) {s s' : State}
    (hm : s'.mem = setCell w s.mem sp v) (hi : s'.input = s.input) (ho : s'.out = s.out) :
    Result sp (v % 2 ^ w) s s' where
  val := by rw [hm, setCell_same hsp]
  below c hc := by rw [hm, setCell_other hsp _ _ (by omega)]
  input := hi
  out := ho

theorem write_other {w a v c : ℕ} {s s' : State} (hm : s'.mem = setCell w s.mem a v)
    (ha : a < 2 ^ w) (hc : c ≠ a) : s'.mem c = s.mem c := by
  rw [hm, setCell_other ha _ _ hc]

/-! ### The loop of a sum or product -/

theorem loopCode_spec {w K : ℕ} (hK : K ≤ 2 ^ w) {op : Op} {init : ℕ}
    {boundC body : Code} {sp : ℕ} (hsp : sp + 5 ≤ K) {s : State} {N Tn : ℕ}
    (hbound : ∃ s₁ k₁, Exec w boundC s s₁ k₁ ∧ k₁ ≤ Tn ∧ Result (sp + 1) N s s₁)
    (hN : N < 2 ^ w) (F Tb : ℕ → ℕ) (hF : ∀ i < N, F i < 2 ^ w)
    (hbody : ∀ i < N, ∀ t : State, (∀ c < sp, t.mem c = s.mem c) → t.mem (sp + 2) = i →
      t.input = s.input →
      ∃ t' k, Exec w body t t' k ∧ k ≤ Tb i ∧ Result (sp + 4) (F i) t t')
    (g : ℕ → ℕ) (hg0 : g 0 = init % 2 ^ w) (hg : ∀ i, g (i + 1) = op.apply w (g i) (F i)) :
    ∃ s' k, Exec w (Ex.loopCode op init boundC body sp) s s' k ∧
      k ≤ Tn + 4 + ∑ i ∈ Finset.range N, (Tb i + 6) ∧ Result sp (g N) s s' := by
  have hlt : ∀ j, j < 5 → sp + j < 2 ^ w := fun j hj => by omega
  have hglt : ∀ i, g i < 2 ^ w := by
    intro i; induction i with
    | zero => rw [hg0]; exact Nat.mod_lt _ (by positivity)
    | succ i ih => rw [hg]; exact op.apply_lt ih
  obtain ⟨s₁, k₁, he₁, hk₁, hr₁⟩ := hbound
  have hm1 : (sp + 1) % 2 ^ w = sp + 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (sp + 2) % 2 ^ w = sp + 2 := Nat.mod_eq_of_lt (by omega)
  have hm4 : (sp + 4) % 2 ^ w = sp + 4 := Nat.mod_eq_of_lt (by omega)
  -- the three initializing instructions
  obtain ⟨s₂, he₂, hm₂, hi₂, ho₂⟩ := exec_write (w := w) (i := .set sp init) (s := s₁) (a := sp) (v := init) trivial rfl
  obtain ⟨s₃, he₃, hm₃, hi₃, ho₃⟩ := exec_write (w := w) (i := .set (sp + 2) 0) (s := s₂) (a := sp + 2) (v := 0) trivial rfl
  have hr₂ := result_write (by omega) hm₂ hi₂ ho₂
  have hr₃ := result_write (by omega) hm₃ hi₃ ho₃
  obtain ⟨s₄, he₄, hm₄, hi₄, ho₄⟩ := exec_write (w := w) (i := .sub (sp + 3) (sp + 1) (sp + 2))
    (s := s₃) (a := sp + 3) (v := s₃.mem (sp + 1) - s₃.mem (sp + 2)) trivial
    (by simp only [Instr.effect, hm1, hm2])
  have hr₄ := result_write (by omega) hm₄ hi₄ ho₄
  -- the loop invariant, `j` iterations remaining
  let I : ℕ → State → Prop := fun j t =>
    j ≤ N ∧ (∀ c < sp, t.mem c = s.mem c) ∧ t.mem sp = g (N - j) ∧ t.mem (sp + 1) = N ∧
      t.mem (sp + 2) = N - j ∧ t.mem (sp + 3) = j ∧ t.input = s.input ∧ t.out = s.out
  have hloop := Spec.loop (w := w) (a := sp + 3) (c := Ex.loopBody op body sp) I
    (fun j => Tb (N - (j + 1)) + 4)
    (fun t ht => by rw [Nat.mod_eq_of_lt (by omega)]; exact ht.2.2.2.2.2.1)
    (fun j t ht => by rw [Nat.mod_eq_of_lt (by omega), ht.2.2.2.2.2.1]; omega)
    (by
      intro j t ht
      obtain ⟨hj, hb, hacc, hN', hi, hr, hin, hout⟩ := ht
      obtain ⟨t₁, k₁, ex₁, hk₁, r₁⟩ := hbody (N - (j + 1)) (by omega) t hb hi hin
      have v₁ : ∀ c < sp + 4, t₁.mem c = t.mem c := r₁.below
      obtain ⟨t₂, ex₂, hm₂, hi₂, ho₂⟩ := exec_write (w := w) (s := t₁) (a := sp)
        (v := op.apply w (t₁.mem sp) (t₁.mem (sp + 4))) (op_plain op _ _ _)
        (op_effect op sp sp (sp + 4) t₁ (by omega) (by omega)
          (by rw [v₁ sp (by omega), hacc]; exact hglt _) (by rw [r₁.val]; exact hF _ (by omega)))
      have q₂ := result_write (by omega) hm₂ hi₂ ho₂
      obtain ⟨t₃, ex₃, hm₃, hi₃, ho₃⟩ := exec_write (w := w) (i := .set (sp + 4) 1) (s := t₂) (a := sp + 4) (v := 1) trivial rfl
      have q₃ := result_write (by omega) hm₃ hi₃ ho₃
      obtain ⟨t₄, ex₄, hm₄, hi₄, ho₄⟩ := exec_write (w := w) (i := .add (sp + 2) (sp + 2) (sp + 4))
        (s := t₃) (a := sp + 2) (v := t₃.mem (sp + 2) + t₃.mem (sp + 4)) trivial
        (by simp only [Instr.effect, hm2, hm4])
      have q₄ := result_write (by omega) hm₄ hi₄ ho₄
      obtain ⟨t₅, ex₅, hm₅, hi₅, ho₅⟩ := exec_write (w := w) (i := .sub (sp + 3) (sp + 1) (sp + 2))
        (s := t₄) (a := sp + 3) (v := t₄.mem (sp + 1) - t₄.mem (sp + 2)) trivial
        (by simp only [Instr.effect, hm1, hm2])
      have q₅ := result_write (by omega) hm₅ hi₅ ho₅
      -- values of the cells after each step
      have a₁ : t₁.mem (sp + 1) = N := by rw [v₁ _ (by omega)]; exact hN'
      have a₂ : t₁.mem (sp + 2) = N - (j + 1) := by rw [v₁ _ (by omega)]; exact hi
      have e2 : t₂.mem sp = g (N - j) := by
        rw [q₂.val, Nat.mod_eq_of_lt (op.apply_lt (by rw [v₁ sp (by omega), hacc]; exact hglt _)),
          v₁ sp (by omega), hacc, r₁.val, show N - j = N - (j + 1) + 1 by omega, hg]
      have e3 : t₃.mem (sp + 4) = 1 % 2 ^ w := q₃.val
      have e3' : t₃.mem (sp + 2) = N - (j + 1) := by
        rw [q₃.below _ (by omega), write_other hm₂ (by omega) (by omega), a₂]
      have e4 : t₄.mem (sp + 2) = N - j := by
        rw [q₄.val, e3', e3]
        have h1 : 1 % 2 ^ w = 1 ∨ w = 0 := by
          rcases Nat.eq_zero_or_pos w with hw | hw
          · exact Or.inr hw
          · exact Or.inl (Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)))
        rcases h1 with h1 | h1
        · rw [h1, Nat.mod_eq_of_lt (show N - (j + 1) + 1 < 2 ^ w by omega)]; omega
        · subst h1; simp at hN; omega
      have e4' : t₄.mem (sp + 1) = N := by
        rw [q₄.below _ (by omega), q₃.below _ (by omega), write_other hm₂ (by omega) (by omega), a₁]
      refine ⟨t₅, k₁ + (1 + (1 + (1 + 1))),
        .seq ex₁ (.seq ex₂ (.seq ex₃ (.seq ex₄ ex₅))), by omega, ?_⟩
      refine ⟨by omega, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [q₅.below _ (by omega), q₄.below _ (by omega), q₃.below _ (by omega),
          q₂.below _ (by omega), v₁ _ (by omega)]; exact hb c hc
      · rw [q₅.below _ (by omega), q₄.below _ (by omega), q₃.below _ (by omega)]; exact e2
      · rw [q₅.below _ (by omega)]; exact e4'
      · rw [q₅.below _ (by omega)]; exact e4
      · rw [q₅.val, e4, e4', Nat.mod_eq_of_lt (show N - (N - j) < 2 ^ w by omega)]; omega
      · rw [q₅.input, q₄.input, q₃.input, q₂.input, r₁.input]; exact hin
      · rw [q₅.out, q₄.out, q₃.out, q₂.out, r₁.out]; exact hout)
    N
  have hI : I N s₄ := by
    refine ⟨le_rfl, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr₄.below _ (by omega), hr₃.below _ (by omega), hr₂.below _ (by omega),
        hr₁.below _ (by omega)]
    · rw [hr₄.below _ (by omega), hr₃.below _ (by omega), hr₂.val, Nat.sub_self, hg0]
    · rw [hr₄.below _ (by omega), hr₃.below _ (by omega), write_other hm₂ (by omega) (by omega),
        hr₁.val]
    · rw [hr₄.below _ (by omega), hr₃.val, Nat.sub_self, Nat.zero_mod]
    · rw [hr₄.val, hr₃.below _ (by omega), write_other hm₂ (by omega) (by omega), hr₁.val, hr₃.val,
        Nat.zero_mod, Nat.sub_zero, Nat.mod_eq_of_lt hN]
    · rw [hr₄.input, hr₃.input, hr₂.input, hr₁.input]
    · rw [hr₄.out, hr₃.out, hr₂.out, hr₁.out]
  obtain ⟨s₅, k₅, he₅, hk₅, hI₅⟩ := hloop s₄ hI
  refine ⟨s₅, k₁ + (1 + (1 + (1 + k₅))), .seq he₁ (.seq he₂ (.seq he₃ (.seq he₄ he₅))), ?_, ?_⟩
  · have hrefl : ∑ j ∈ Finset.range N, (Tb (N - (j + 1)) + 4 + 2) =
        ∑ i ∈ Finset.range N, (Tb i + 6) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [show N - (N - 1 - j + 1) = j by omega]
    omega
  · obtain ⟨-, hb, hacc, -, -, -, hin, hout⟩ := hI₅
    exact ⟨by rw [hacc, Nat.sub_zero], hb, hin, hout⟩

theorem Result.after {sp v v' : ℕ} {s s₁ s₂ : State} (h₁ : Result sp v s s₁)
    (h₂ : Result sp v' s₁ s₂) : Result sp v' s s₂ where
  val := h₂.val
  below c hc := (h₂.below c hc).trans (h₁.below c hc)
  input := h₂.input.trans h₁.input
  out := h₂.out.trans h₁.out

theorem Ex.height_pos (e : Ex) : 1 ≤ e.height := by
  induction e <;> simp only [Ex.height] <;> omega

theorem upd_cells {ρc : ℕ → ℕ} {sp c : ℕ} (hc : ∀ k, ρc k < sp) (hcs : c < sp) (y : ℕ) :
    ∀ k, Function.update ρc y c k < sp := Ex.upd_lt hc hcs y

theorem upd_mem {s : State} {ρ ρc : ℕ → ℕ} (hm : ∀ k, s.mem (ρc k) = ρ k) {c v : ℕ}
    (hcv : s.mem c = v) (y : ℕ) :
    ∀ k, s.mem (Function.update ρc y c k) = Function.update ρ y v k := fun k => by
  by_cases h : k = y
  · subst h; simpa using hcv
  · simpa [Function.update_of_ne h] using hm k

/-! ### The compiler theorem -/

/-- **Correctness of the compiler.** With the variables of `ρ` in the cells `ρc` (all
below `sp`), cell `0` holding `0`, and `sp + height` cells available, the compiled
expression writes its value to `sp`, changes no cell below `sp`, and executes at most
`cost` instructions. -/
theorem Ex.compile_spec {w K : ℕ} (hK : K ≤ 2 ^ w) (x : List ℕ) (e : Ex) :
    ∀ (ρ ρc : ℕ → ℕ) (sp : ℕ) (s : State), 1 ≤ sp → sp + e.height ≤ K →
      (∀ k, ρc k < sp) → (∀ k, s.mem (ρc k) = ρ k) →
      (∀ k, ρ k < 2 ^ w) → s.mem 0 = 0 → s.input = x →
      ∃ s' k, Exec w (e.compile ρc sp) s s' k ∧ k ≤ e.cost w x ρ ∧
        Result sp (e.eval w x ρ) s s' := by
  induction e with
  | lit n =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    have hsp : sp < 2 ^ w := by simp only [Ex.height] at hh; omega
    obtain ⟨s', ex, hm', hi', ho'⟩ := exec_write (w := w) (i := .set sp n) (s := s) (a := sp)
      (v := n) trivial rfl
    exact ⟨s', 1, ex, le_rfl, result_write hsp hm' hi' ho'⟩
  | var k =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    have hsp : sp < 2 ^ w := by simp only [Ex.height] at hh; omega
    have hck : ρc k % 2 ^ w = ρc k := Nat.mod_eq_of_lt (by have := hc k; omega)
    obtain ⟨s', ex, hm', hi', ho'⟩ := exec_write (w := w) (i := .add sp (ρc k) 0) (s := s)
      (a := sp) (v := s.mem (ρc k) + s.mem 0) trivial
      (by simp only [Instr.effect, hck, Nat.zero_mod])
    have r := result_write hsp hm' hi' ho'
    rw [hm k, h0, Nat.add_zero, Nat.mod_eq_of_lt (hv k)] at r
    exact ⟨s', 1, ex, le_rfl, r⟩
  | bin op a b iha ihb =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    simp only [Ex.height] at hh
    have := le_max_left a.height (b.height + 1); have := le_max_right a.height (b.height + 1); have := Ex.height_pos a; have := Ex.height_pos b
    have hsp : sp + 1 < 2 ^ w := by omega
    obtain ⟨s₁, k₁, ex₁, hk₁, r₁⟩ := iha ρ ρc sp s h1 (by omega) hc hm hv h0 hx
    obtain ⟨s₂, k₂, ex₂, hk₂, r₂⟩ := ihb ρ ρc (sp + 1) s₁ (by omega)
      (by omega) (fun k => by have := hc k; omega)
      (fun k => by rw [r₁.below _ (hc k)]; exact hm k) hv (by rw [r₁.below 0 (by omega)]; exact h0)
      (by rw [r₁.input]; exact hx)
    have r₁₂ := r₁.trans r₂ (by omega)
    have va := Ex.eval_lt x a ρ hv
    have vb := Ex.eval_lt x b ρ hv
    obtain ⟨s₃, ex₃, hm₃, hi₃, ho₃⟩ := exec_write (w := w) (i := op.instr sp sp (sp + 1)) (s := s₂)
      (a := sp) (v := op.apply w (s₂.mem sp) (s₂.mem (sp + 1))) (op_plain _ _ _ _)
      (op_effect op sp sp (sp + 1) s₂ (by omega) hsp (by rw [r₁₂.val]; exact va)
        (by rw [r₂.val]; exact vb))
    have r₃ := result_write (by omega) hm₃ hi₃ ho₃
    rw [r₁₂.val, r₂.val, Nat.mod_eq_of_lt (op.apply_lt va)] at r₃
    exact ⟨s₃, k₁ + (k₂ + 1), .seq ex₁ (.seq ex₂ ex₃), by simp only [Ex.cost]; omega, r₁₂.after r₃⟩
  | inp a iha =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    simp only [Ex.height] at hh
    have := Ex.height_pos a
    have hsp : sp < 2 ^ w := by omega
    obtain ⟨s₁, k₁, ex₁, hk₁, r₁⟩ := iha ρ ρc sp s h1 hh hc hm hv h0 hx
    have va := Ex.eval_lt x a ρ hv
    obtain ⟨s₂, ex₂, hm₂, hi₂, ho₂⟩ := exec_write (w := w) (i := .inputLoad sp sp) (s := s₁)
      (a := sp) (v := s₁.input[s₁.mem sp]?.getD 0) trivial
      (by simp only [Instr.effect, Nat.mod_eq_of_lt hsp, r₁.val, Nat.mod_eq_of_lt va])
    have r₂ := result_write hsp hm₂ hi₂ ho₂
    rw [r₁.val, r₁.input, hx] at r₂
    exact ⟨s₂, k₁ + 1, .seq ex₁ ex₂, by simp only [Ex.cost]; omega, r₁.after r₂⟩
  | not a iha =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    simp only [Ex.height] at hh
    have := Ex.height_pos a
    have hsp : sp < 2 ^ w := by omega
    obtain ⟨s₁, k₁, ex₁, hk₁, r₁⟩ := iha ρ ρc sp s h1 hh hc hm hv h0 hx
    obtain ⟨s₂, ex₂, hm₂, hi₂, ho₂⟩ := exec_write (w := w) (i := .not sp sp) (s := s₁)
      (a := sp) (v := 2 ^ w - 1 - s₁.mem sp) trivial
      (by simp only [Instr.effect, Nat.mod_eq_of_lt hsp])
    have r₂ := result_write hsp hm₂ hi₂ ho₂
    rw [r₁.val, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := w); omega)] at r₂
    exact ⟨s₂, k₁ + 1, .seq ex₁ ex₂, by simp only [Ex.cost]; omega, r₁.after r₂⟩
  | ite c a b ihc iha ihb =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    simp only [Ex.height] at hh
    have := le_max_left c.height (max a.height b.height); have := le_max_right c.height (max a.height b.height); have := le_max_left a.height b.height; have := le_max_right a.height b.height; have := Ex.height_pos c
    have hsp : sp < 2 ^ w := by omega
    obtain ⟨s₁, k₁, ex₁, hk₁, r₁⟩ := ihc ρ ρc sp s h1 (by omega) hc hm hv h0 hx
    have hm₁ : ∀ k, s₁.mem (ρc k) = ρ k := fun k => by
      rw [r₁.below _ (hc k)]; exact hm k
    have h0₁ : s₁.mem 0 = 0 := by rw [r₁.below 0 (by omega)]; exact h0
    by_cases hz : c.eval w x ρ = 0
    · obtain ⟨s₂, k₂, ex₂, hk₂, r₂⟩ := iha ρ ρc sp s₁ h1 (by omega) hc hm₁ hv h0₁
        (by rw [r₁.input]; exact hx)
      refine ⟨s₂, k₁ + (k₂ + 1), .seq ex₁ (.ifz_zero (by rw [Nat.mod_eq_of_lt hsp, r₁.val, hz]) ex₂),
        by simp only [Ex.cost, hz, if_true]; omega, ?_⟩
      simp only [Ex.eval, hz, if_true]; exact r₁.after r₂
    · obtain ⟨s₂, k₂, ex₂, hk₂, r₂⟩ := ihb ρ ρc sp s₁ h1 (by omega) hc hm₁ hv h0₁
        (by rw [r₁.input]; exact hx)
      refine ⟨s₂, k₁ + (k₂ + 2), .seq ex₁ (.ifz_ne (by rw [Nat.mod_eq_of_lt hsp, r₁.val]; exact hz) ex₂),
        by simp only [Ex.cost, hz, if_false]; omega, ?_⟩
      simp only [Ex.eval, hz, if_false]; exact r₁.after r₂
  | lett y a b iha ihb =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    simp only [Ex.height] at hh
    have := le_max_left a.height (b.height + 1); have := le_max_right a.height (b.height + 1); have := Ex.height_pos a; have := Ex.height_pos b
    have hsp : sp + 1 < 2 ^ w := by omega
    obtain ⟨s₁, k₁, ex₁, hk₁, r₁⟩ := iha ρ ρc sp s h1 (by omega) hc hm hv h0 hx
    have va := Ex.eval_lt x a ρ hv
    obtain ⟨s₂, k₂, ex₂, hk₂, r₂⟩ := ihb (Function.update ρ y (a.eval w x ρ))
      (Function.update ρc y sp) (sp + 1) s₁ (by omega) (by omega)
      (upd_cells (fun k => by have := hc k; omega) (by omega) y)
      (upd_mem (fun k => by rw [r₁.below _ (hc k)]; exact hm k) r₁.val y)
      (Ex.upd_lt hv va y)
      (by rw [r₁.below 0 (by omega)]; exact h0) (by rw [r₁.input]; exact hx)
    have r₁₂ := r₁.trans r₂ (by omega)
    have vb := Ex.eval_lt x b _ (Ex.upd_lt hv va y)
    obtain ⟨s₃, ex₃, hm₃, hi₃, ho₃⟩ := exec_write (w := w) (i := .add sp (sp + 1) 0) (s := s₂)
      (a := sp) (v := s₂.mem (sp + 1) + s₂.mem 0) trivial
      (by simp only [Instr.effect, Nat.mod_eq_of_lt hsp, Nat.zero_mod])
    have r₃ := result_write (by omega) hm₃ hi₃ ho₃
    rw [r₂.val, r₁₂.below 0 (by omega), h0, Nat.add_zero, Nat.mod_eq_of_lt vb] at r₃
    exact ⟨s₃, k₁ + (k₂ + 1), .seq ex₁ (.seq ex₂ ex₃), by simp only [Ex.cost]; omega, r₁₂.after r₃⟩
  | sum y n b ihn ihb =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    simp only [Ex.height] at hh
    have := le_max_left (n.height + 1) (b.height + 4); have := le_max_right (n.height + 1) (b.height + 4); have := Ex.height_pos n; have := Ex.height_pos b
    have hN := Ex.eval_lt x n ρ hv
    obtain ⟨s', k, ex, hk, r⟩ := loopCode_spec (w := w) (K := K) (op := .add) (init := 0) hK
      (sp := sp) (s := s) (by omega)
      (ihn ρ ρc (sp + 1) s (by omega) (by omega) (fun k => by have := hc k; omega) hm hv h0 hx)
      hN (fun i => b.eval w x (Function.update ρ y i))
      (fun i => b.cost w x (Function.update ρ y i))
      (fun i hi => Ex.eval_lt x b _ (Ex.upd_lt hv (by omega) y))
      (fun i hi t hb ht hti => ihb (Function.update ρ y i) (Function.update ρc y (sp + 2)) (sp + 4) t
        (by omega) (by omega) (upd_cells (fun k => by have := hc k; omega) (by omega) y)
        (upd_mem (fun k => by rw [hb _ (hc k)]; exact hm k) ht y)
        (Ex.upd_lt hv (by omega) y)
        (by rw [hb 0 (by omega)]; exact h0) (by rw [hti]; exact hx))
      (fun i => (∑ j ∈ Finset.range i, b.eval w x (Function.update ρ y j)) % 2 ^ w) (by simp)
      (fun i => by simp only [Op.apply, Finset.sum_range_succ, Nat.mod_add_mod])
    exact ⟨s', k, ex, by simp only [Ex.cost]; exact hk, r⟩
  | prod y n b ihn ihb =>
    intro ρ ρc sp s h1 hh hc hm hv h0 hx
    simp only [Ex.height] at hh
    have := le_max_left (n.height + 1) (b.height + 4); have := le_max_right (n.height + 1) (b.height + 4); have := Ex.height_pos n; have := Ex.height_pos b
    have hN := Ex.eval_lt x n ρ hv
    obtain ⟨s', k, ex, hk, r⟩ := loopCode_spec (w := w) (K := K) (op := .mul) (init := 1) hK
      (sp := sp) (s := s) (by omega)
      (ihn ρ ρc (sp + 1) s (by omega) (by omega) (fun k => by have := hc k; omega) hm hv h0 hx)
      hN (fun i => b.eval w x (Function.update ρ y i))
      (fun i => b.cost w x (Function.update ρ y i))
      (fun i hi => Ex.eval_lt x b _ (Ex.upd_lt hv (by omega) y))
      (fun i hi t hb ht hti => ihb (Function.update ρ y i) (Function.update ρc y (sp + 2)) (sp + 4) t
        (by omega) (by omega) (upd_cells (fun k => by have := hc k; omega) (by omega) y)
        (upd_mem (fun k => by rw [hb _ (hc k)]; exact hm k) ht y)
        (Ex.upd_lt hv (by omega) y)
        (by rw [hb 0 (by omega)]; exact h0) (by rw [hti]; exact hx))
      (fun i => (∏ j ∈ Finset.range i, b.eval w x (Function.update ρ y j)) % 2 ^ w) (by simp)
      (fun i => by simp only [Op.apply, Finset.prod_range_succ, Nat.mod_mul_mod])
    exact ⟨s', k, ex, by simp only [Ex.cost]; exact hk, r⟩

end Lax158776Proofs.Machine
