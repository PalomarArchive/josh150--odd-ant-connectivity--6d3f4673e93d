module

public import I55Sym
@[expose] public section

/-! # I55: any two possible window states are linked -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace I55

variable {n : ℕ} [NeZero n] {w : ZMod n → Letter}

/-- Move the board so that the point `(a, a)` goes to the origin of the new coordinates. -/
def shiftState (a : ℤ) (s : State n) : State n :=
  ⟨fun e => s.phase (e.1 + a, e.2.1 + a, e.2.2), (s.pos.1 - a, s.pos.2 - a), s.dir⟩

theorem shift_step (a : ℤ) (s : State n) : step w (shiftState a s) = shiftState a (step w s) := by
  obtain ⟨p, ⟨x, y⟩, d⟩ := s
  have e : edge (x, y) d = ((edge (x-a, y-a) d).1 + a, (edge (x-a, y-a) d).2.1 + a,
      (edge (x-a, y-a) d).2.2) := by
    cases d <;> simp [edge] <;> ring
  simp only [step, shiftState, ← e]
  congr 1
  · funext f
    by_cases h : f = edge (x-a, y-a) d
    · rw [h, Function.update_self, ← e, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne]
      rw [e]; intro h'; apply h
      simp only [Prod.mk.injEq, add_left_inj] at h'
      exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2)
  · cases w (p (edge (x, y) d))
    · rfl
    · cases d <;> simp [go] <;> ring

theorem shift_bal {c : ℤ → ℤ → ZMod 2} (a : ℤ) {s : State n} (h : Bal w c s) :
    Bal w (fun x y => c (x+a) (y+a)) (shiftState a s) := by
  intro x y
  have := h (x+a) (y+a)
  rw [show x + a - 1 = x - 1 + a by ring, show y + a - 1 = y - 1 + a by ring] at this
  have e : (shiftState a s).pos = (x, y) ↔ s.pos = (x+a, y+a) := by
    simp only [shiftState, Prod.ext_iff]; omega
  simp only [e]; exact this

theorem shift_back (a : ℤ) (s : State n) : shiftState a (shiftState (-a) s) = s := by
  obtain ⟨p, ⟨x, y⟩, d⟩ := s; simp [shiftState]

/-- The theorem for window properties `F`: constant on charge states, for any finite window and
any right-hand side of the charge equation. -/
theorem const_finite (g : Good w) (odd : Odd (count w .R n)) (c : ℤ → ℤ → ZMod 2)
    (W : Finset Edge) : Const w c (fun e => e ∈ W) := by
  intro F I s s' h h'
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ e ∈ W, |e.1| + |e.2.1| ≤ a := by
    refine ⟨(∑ e ∈ W, (|e.1| + |e.2.1|)).toNat, fun e he => ?_⟩
    have := Finset.single_le_sum (f := fun e : Edge => |e.1| + |e.2.1|)
      (fun e _ => by positivity) he
    omega
  have J : Inv w (fun x y => c (x + -a) (y + -a)) (Tri 0 (4*a+1)) (fun s => F (shiftState a s)) := by
    have back : ∀ s : State n, Bal w (fun x y => c (x + -a) (y + -a)) s → Bal w c (shiftState a s) := by
      intro s h; have := shift_bal (a := (a:ℤ)) h; simpa using this
    constructor
    · intro s h
      simp only [← shift_step]; exact I.step _ (back s h)
    · intro s s' h h' p d e
      refine I.look _ _ (back s h) (back s' h') (by simp [shiftState, p]) d fun f hf => ?_
      have := ha f hf
      have := abs_le.mp (show |f.1| ≤ a by have := abs_nonneg f.2.1; omega)
      have := abs_le.mp (show |f.2.1| ≤ a by have := abs_nonneg f.1; omega)
      exact e _ (by simp only [Tri]; omega)
  have := tri_const (c := fun x y => c (x + -a) (y + -a)) g odd (4*a) 0 le_rfl (by push_cast; ring) _ J
    (shiftState (-a) s) (shiftState (-a) s') (shift_bal _ h) (shift_bal _ h')
  simpa only [shift_back] using this

/-- **I55.** For every word with a positive even number of `L`'s and an odd number of `R`'s, every
finite odd set of sources and every finite window, any two possible window states are linked. -/
theorem main : Statement := by
  intro n _ w hL eL oR C _ W z z' ⟨s, hs, es⟩ ⟨s', hs', es'⟩
  have g : Good w := ⟨hL, eL, oR.pos⟩
  rw [charge_iff] at hs hs'
  have I : Inv w (fun x y => if (x, y) ∈ C then 1 else 0) (fun e => e ∈ W)
      (fun s => Linked w C W z (look W s)) := by
    constructor
    · intro s h
      have l : Linked w C W (look W s) (look W (step w s)) :=
        .rel _ _ ⟨s, (charge_iff w C s).mpr h, rfl, rfl⟩
      exact propext ⟨fun a => a.trans _ _ _ l.symm, fun a => a.trans _ _ _ l⟩
    · intro s s' _ _ p d a
      have : look W s' = look W s := by
        simp only [look, p, d, WindowState.mk.injEq, and_true]
        funext e; exact a e e.2
      simp only [this]
  have := const_finite g oR _ W _ I s s' hs hs'
  simp only [es, es'] at this
  rw [this]
  exact .refl z

end I55
