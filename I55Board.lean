module

public import I55Phase
@[expose] public section

/-! # The charge equation in bits, and moving the pose outside a window -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace I55

variable {n : ℕ} [NeZero n] (w : ZMod n → Letter)

/-- The charge equation in mark bits, for any prescribed right-hand side `c`. -/
def Bal (c : ℤ → ℤ → ZMod 2) (s : State n) : Prop :=
  ∀ x y, mk w (s.phase (x, y-1, true)) + mk w (s.phase (x, y, false))
    + mk w (s.phase (x, y, true)) + mk w (s.phase (x-1, y, false))
    + (if s.pos = (x, y) then 1 else 0) = c x y

theorem zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
theorem two0 : (2 : ZMod 2) = 0 := rfl

theorem charge_iff' (C : Vertex → Prop) [DecidablePred C] (s : State n) :
    (∀ v, C v ↔ Xor (Odd (markedDegree w s v)) (v = s.pos)) ↔
      Bal w (fun x y => if C (x, y) then 1 else 0) s := by
  have key : ∀ x y, (C (x, y) ↔ Xor (Odd (markedDegree w s (x, y))) ((x, y) = s.pos)) ↔
      mk w (s.phase (x, y-1, true)) + mk w (s.phase (x, y, false))
    + mk w (s.phase (x, y, true)) + mk w (s.phase (x-1, y, false))
    + (if s.pos = (x, y) then 1 else 0) = if C (x, y) then 1 else 0 := by
    intro x y
    have e : ((x, y) = s.pos) = (s.pos = (x, y)) := propext eq_comm
    have d : Odd (markedDegree w s (x, y)) ↔
        mk w (s.phase (x, y-1, true)) + mk w (s.phase (x, y, false))
        + mk w (s.phase (x, y, true)) + mk w (s.phase (x-1, y, false)) = 1 := by
      rw [← ZMod.natCast_eq_one_iff_odd]
      simp only [markedDegree, marked_iff, edge, List.filter_cons, List.filter_nil]
      generalize mk w (s.phase (x, y-1, true)) = a1
      generalize mk w (s.phase (x, y, false)) = a2
      generalize mk w (s.phase (x, y, true)) = a3
      generalize mk w (s.phase (x-1, y, false)) = a4
      revert a1 a2 a3 a4; decide
    rw [e, d]
    generalize mk w (s.phase (x, y-1, true)) + mk w (s.phase (x, y, false))
        + mk w (s.phase (x, y, true)) + mk w (s.phase (x-1, y, false)) = a
    by_cases h1 : s.pos = (x, y) <;> by_cases h2 : C (x, y) <;> simp only [h1, h2, ite_true, ite_false] <;>
      revert a <;> decide
  constructor
  · intro h x y; exact (key x y).mp (h (x, y))
  · rintro h ⟨x, y⟩; exact (key x y).mpr (h x y)

theorem charge_iff (C : Finset Vertex) (s : State n) :
    Charge w C s ↔ Bal w (fun x y => if (x, y) ∈ C then 1 else 0) s :=
  charge_iff' w (fun v => v ∈ C) s

variable {w}

/-- A change of one phase, and the pose, that keeps the balance: the bit at the edge changes
exactly when the vertex moves across it. -/
theorem Bal.move (_g : Good w) {c : ℤ → ℤ → ZMod 2} {s s' : State n} (h : Bal w c s) (d : Dir)
    (b : s'.pos = s.pos ∧ mk w (s'.phase (edge s.pos d)) = mk w (s.phase (edge s.pos d)) ∨
      s'.pos = go s.pos d ∧ mk w (s'.phase (edge s.pos d)) = mk w (s.phase (edge s.pos d)) + 1)
    (o : ∀ e, e ≠ edge s.pos d → s'.phase e = s.phase e) : Bal w c s' := by
  rcases b with ⟨p, b⟩ | ⟨p, b⟩
  · have all : ∀ e, mk w (s'.phase e) = mk w (s.phase e) := fun e => by
      by_cases he : e = edge s.pos d
      · rw [he, b]
      · rw [o e he]
    intro x y; have := h x y; simpa only [all, p] using this
  · have all : ∀ e, mk w (s'.phase e) = mk w (s.phase e) + if e = edge s.pos d then 1 else 0 :=
      fun e => by
      by_cases he : e = edge s.pos d
      · rw [he, b]; simp
      · rw [o e he]; simp [he]
    intro x y
    have h := h x y
    simp only [all, p]
    obtain ⟨⟨a, b⟩, d0, f⟩ : ∃ q : Vertex, ∃ d0 : Unit, s.pos = q := ⟨s.pos, (), rfl⟩
    rw [f] at h ⊢
    generalize mk w (s.phase (x, y-1, true)) = a1 at *
    generalize mk w (s.phase (x, y, false)) = a2 at *
    generalize mk w (s.phase (x, y, true)) = a3 at *
    generalize mk w (s.phase (x-1, y, false)) = a4 at *
    cases d <;> simp only [edge, go, Prod.mk.injEq, and_true, and_false, ite_false,
        reduceCtorEq] at h ⊢ <;> split_ifs at h ⊢ <;>
      first
      | omega
      | (linear_combination h)
      | (linear_combination h + two0)

theorem Bal.step (g : Good w) {c : ℤ → ℤ → ZMod 2} {s : State n} (h : Bal w c s) :
    Bal w c (step w s) := by
  refine h.move g s.dir ?_ ?_
  · rcases e : w (s.phase (edge s.pos s.dir)) with _ | _
    · left; simp [I55.step, e, mk_succ g]
    · right; simp [I55.step, e, mk_succ g]
  · intro e he; simp [I55.step, he]

/-- Changing the mark bits around any set of unit squares keeps the balance. The square with
northwest corner `(x, y)` is switched by `φ x y`. -/
theorem Bal.flip {c : ℤ → ℤ → ZMod 2} {s s' : State n} (h : Bal w c s) (p : s'.pos = s.pos)
    (φ : ℤ → ℤ → ZMod 2)
    (h0 : ∀ x y, mk w (s'.phase (x, y, false)) = mk w (s.phase (x, y, false)) + φ x y + φ x (y-1))
    (h1 : ∀ x y, mk w (s'.phase (x, y, true)) = mk w (s.phase (x, y, true)) + φ x y + φ (x-1) y) :
    Bal w c s' := by
  intro x y
  have := h x y
  rw [h0, h0, h1, h1, p]
  linear_combination this + (φ x y + φ (x-1) y + φ x (y-1) + φ (x-1) (y-1)) * two0

/-- `F` is a property of plane states that no ant step changes and that shows only what the window
`W` and the pose determine. -/
structure Inv (w : ZMod n → Letter) (c : ℤ → ℤ → ZMod 2) (W : Edge → Prop) (F : State n → Prop) :
    Prop where
  step : ∀ s, Bal w c s → F (I55.step w s) = F s
  look : ∀ s s', Bal w c s → Bal w c s' → s'.pos = s.pos → s'.dir = s.dir →
    (∀ e, W e → s'.phase e = s.phase e) → F s' = F s

/-- From any state with pose `p` there is one with pose `q`, the same window and the same `F`. -/
def To (w : ZMod n → Letter) (c : ℤ → ℤ → ZMod 2) (W : Edge → Prop) (F : State n → Prop)
    (p q : Vertex × Dir) : Prop :=
  ∀ s, Bal w c s → s.pos = p.1 → s.dir = p.2 → ∃ s', Bal w c s' ∧ s'.pos = q.1 ∧ s'.dir = q.2 ∧
    (∀ e, W e → s'.phase e = s.phase e) ∧ F s' = F s

def Conn (w : ZMod n → Letter) (c : ℤ → ℤ → ZMod 2) (W : Edge → Prop) (F : State n → Prop)
    (p q : Vertex × Dir) : Prop := To w c W F p q ∧ To w c W F q p

section conn
variable {c : ℤ → ℤ → ZMod 2} {W : Edge → Prop} {F : State n → Prop}

theorem To.trans {p q r} (a : To w c W F p q) (b : To w c W F q r) : To w c W F p r := by
  intro s h h1 h2
  obtain ⟨s', i, i1, i2, i3, i4⟩ := a s h h1 h2
  obtain ⟨s'', j, j1, j2, j3, j4⟩ := b s' i i1 i2
  exact ⟨s'', j, j1, j2, fun e he => (j3 e he).trans (i3 e he), j4.trans i4⟩

theorem Conn.refl (p) : Conn w c W F p p :=
  have : To w c W F p p := fun s h h1 h2 => ⟨s, h, h1, h2, fun _ _ => rfl, rfl⟩
  ⟨this, this⟩
theorem Conn.symm {p q} (a : Conn w c W F p q) : Conn w c W F q p := ⟨a.2, a.1⟩
theorem Conn.trans {p q r} (a : Conn w c W F p q) (b : Conn w c W F q r) : Conn w c W F p r :=
  ⟨a.1.trans b.1, b.2.trans a.2⟩

theorem cw_ccw (d : Dir) : d.cw.ccw = d := by cases d <;> rfl
theorem ccw_cw (d : Dir) : d.ccw.cw = d := by cases d <;> rfl

theorem edge_back (v : Vertex) (d : Dir) : edge (go v d) d.ccw.ccw = edge v d := by
  obtain ⟨x, y⟩ := v; cases d <;> simp [edge, go, Dir.ccw]
theorem go_back (v : Vertex) (d : Dir) : go (go v d) d.ccw.ccw = v := by
  obtain ⟨x, y⟩ := v; cases d <;> simp [go, Dir.ccw]

/-- Write one phase and leave the rest. -/
def put (s : State n) (e : Edge) (q : ZMod n) : State n := { s with phase := Function.update s.phase e q }

@[simp] theorem put_pos (s : State n) (e q) : (put s e q).pos = s.pos := rfl
@[simp] theorem put_dir (s : State n) (e q) : (put s e q).dir = s.dir := rfl
@[simp] theorem put_self (s : State n) (e q) : (put s e q).phase e = q := by simp [put]
theorem put_ne (s : State n) {e e'} (q) (h : e' ≠ e) : (put s e q).phase e' = s.phase e' := by
  simp [put, h]

theorem Bal.put (g : Good w) {s : State n} (h : Bal w c s) (d : Dir) (q)
    (b : mk w q = mk w (s.phase (edge s.pos d))) : Bal w c (put s (edge s.pos d) q) :=
  h.move g d (Or.inl ⟨rfl, by simp [b]⟩) (fun _ he => put_ne s q he)

/-- Crossing an edge outside the window. The phases elsewhere do not change. -/
theorem cross (g : Good w) (I : Inv w c W F) (s : State n) (h : Bal w c s)
    (free : ¬ W (edge s.pos s.dir)) : ∃ s', Bal w c s' ∧ s'.pos = go s.pos s.dir ∧
      s'.dir = s.dir.ccw ∧ (∀ e, e ≠ edge s.pos s.dir → s'.phase e = s.phase e) ∧ F s' = F s := by
  obtain ⟨q, q1, q2⟩ := exists_L g (mk w (s.phase (edge s.pos s.dir)))
  have h1 := h.put g s.dir q q2
  refine ⟨step w (I55.put s (edge s.pos s.dir) q), h1.step g, ?_, ?_, ?_, ?_⟩
  · simp [I55.step, q1]
  · simp [I55.step, q1]
  · intro e he; simp [I55.step, he, put_ne]
  · rw [I.step _ h1]
    exact I.look _ _ h h1 rfl rfl (fun e he => put_ne s q (fun h => free (h ▸ he)))

/-- The same in reverse: the state just before a crossing that led to this pose. -/
theorem uncross (g : Good w) (I : Inv w c W F) (s : State n) (h : Bal w c s)
    (free : ¬ W (edge s.pos s.dir.ccw)) : ∃ s', Bal w c s' ∧ s'.pos = go s.pos s.dir.ccw ∧
      s'.dir = s.dir.cw ∧ (∀ e, e ≠ edge s.pos s.dir.ccw → s'.phase e = s.phase e) ∧
      F s' = F s := by
  obtain ⟨q, q1, q2⟩ := exists_L g (mk w (s.phase (edge s.pos s.dir.ccw)) + 1)
  have e1 : edge (go s.pos s.dir.ccw) s.dir.cw = edge s.pos s.dir.ccw := by
    have := edge_back s.pos s.dir.ccw
    rwa [show s.dir.ccw.ccw.ccw = s.dir.cw by cases s.dir <;> rfl] at this
  have e2 : go (go s.pos s.dir.ccw) s.dir.cw = s.pos := by
    have := go_back s.pos s.dir.ccw
    rwa [show s.dir.ccw.ccw.ccw = s.dir.cw by cases s.dir <;> rfl] at this
  let r : State n := ⟨Function.update s.phase (edge s.pos s.dir.ccw) q, go s.pos s.dir.ccw, s.dir.cw⟩
  have hr : Bal w c r := h.move g s.dir.ccw (Or.inr ⟨rfl, by simp [r, q2]⟩) (fun e he => by simp [r, he])
  have st : step w r = I55.put s (edge s.pos s.dir.ccw) (q+1) := by
    simp [I55.step, r, e1, e2, q1, I55.put, cw_ccw]
  have hs := hr.step g
  refine ⟨r, hr, rfl, rfl, fun e he => by simp [r, he], ?_⟩
  rw [← I.step r hr]
  refine I.look _ _ h hs ?_ ?_ ?_
  · rw [st]; rfl
  · rw [st]; rfl
  · intro e he; rw [st]; exact put_ne s _ (fun h => free (h ▸ he))

theorem conn_cross (g : Good w) (I : Inv w c W F) (v : Vertex) (d : Dir) (free : ¬ W (edge v d)) :
    Conn w c W F (v, d) (go v d, d.ccw) := by
  constructor
  · rintro s h rfl rfl
    obtain ⟨s', a, b, b', o, f⟩ := cross g I s h free
    exact ⟨s', a, b, b', fun e he => o e (fun h => free (h ▸ he)), f⟩
  · intro s h h1 h2
    simp only at h1 h2
    have e : edge s.pos s.dir.ccw = edge v d := by rw [h1, h2, edge_back]
    obtain ⟨s', a, b, b', o, f⟩ := uncross g I s h (by rwa [e])
    refine ⟨s', a, ?_, ?_, fun e' he => o e' (fun h => free (by rw [← e, ← h]; exact he)), f⟩
    · rw [b, h1, h2, go_back]
    · rw [b', h2, ccw_cw]

/-- The four edges of the unit square with northwest corner `(a, b)`. -/
def Square (a b : ℤ) (e : Edge) : Prop :=
  e = (a, b, false) ∨ e = (a, b+1, false) ∨ e = (a, b, true) ∨ e = (a+1, b, true)

/-- Flip the mark bits around one square of free edges, if needed, and write any phase at one of
its edges. -/
theorem set_free (g : Good w) (s : State n) (h : Bal w c s) (a b : ℤ) (e : Edge)
    (he : Square a b e) (fr : ∀ e', Square a b e' → ¬ W e') (q : ZMod n) :
    ∃ s', Bal w c s' ∧ s'.pos = s.pos ∧ s'.dir = s.dir ∧ (∀ e, W e → s'.phase e = s.phase e) ∧
      s'.phase e = q := by
  classical
  choose L hL using fun β => exists_L g β
  let δ : ZMod 2 := mk w q + mk w (s.phase e)
  let ph : Edge → ZMod n := fun e' =>
    if e' = e then q else if Square a b e' then L (mk w (s.phase e') + δ) else s.phase e'
  have m : ∀ e', mk w (ph e') = mk w (s.phase e') + if Square a b e' then δ else 0 := by
    intro e'
    by_cases h1 : e' = e
    · subst h1
      simp only [ph, ite_true, he, δ]; linear_combination (-mk w (s.phase e')) * two0
    · by_cases h2 : Square a b e' <;> simp [ph, h1, h2, (hL _).2]
  refine ⟨⟨ph, s.pos, s.dir⟩, ?_, rfl, rfl, ?_, by simp [ph]⟩
  · refine h.flip rfl (fun x y => if x = a ∧ y = b then δ else 0) ?_ ?_ <;>
    · intro x y
      rw [m, add_assoc]; congr 1
      simp only [Square, Prod.mk.injEq, and_true, and_false, or_false, false_or, reduceCtorEq]
      split_ifs <;> first | omega | simp
  · intro e' h1
    have h2 : ¬ Square a b e' := fun h => fr e' h h1
    have h3 : e' ≠ e := fun h => h2 (h ▸ he)
    simp [ph, h2, h3]

theorem conn_turn (g : Good w) (I : Inv w c W F) (v : Vertex) (d : Dir)
    (a b : ℤ) (he : Square a b (edge v d)) (fr : ∀ e', Square a b e' → ¬ W e') :
    Conn w c W F (v, d) (v, d.cw) := by
  obtain ⟨q, hq⟩ := exists_R g
  have nw := fr _ he
  constructor
  · rintro s h rfl rfl
    obtain ⟨s1, b1, p1, d1, l1, q1⟩ := set_free g s h a b _ he fr q
    refine ⟨step w s1, b1.step g, ?_, ?_, ?_, ?_⟩
    · simp [I55.step, p1, d1, q1, hq]
    · simp [I55.step, p1, d1, q1, hq]
    · intro e h1; rw [← l1 e h1]; simp only [I55.step, p1, d1]
      exact Function.update_of_ne (fun h2 => nw (by rw [← h2]; exact h1)) _ _
    · rw [I.step _ b1]; exact I.look _ _ h b1 p1 d1 l1
  · rintro s h h1 h2
    simp only at h1 h2
    obtain ⟨s1, b1, p1, d1, l1, q1⟩ := set_free g s h a b _ he fr (q+1)
    let r : State n := ⟨Function.update s1.phase (edge v d) q, v, d⟩
    have hr : Bal w c r := by
      have := b1.move (s' := r) g d (Or.inl ⟨by simp [r, p1, h1], ?_⟩) ?_
      · exact this
      · rw [p1, h1, q1, mk_succ g]; simp [r, hq]
      · intro e he; rw [p1, h1] at he; simp [r, he]
    have st : step w r = s1 := by
      have e1 : s1.phase = Function.update s1.phase (edge v d) (q+1) := by
        rw [← q1]; simp
      have : s1 = ⟨s1.phase, v, d.cw⟩ := by rw [← h1, ← p1, ← h2, ← d1]
      rw [this, e1]; simp [I55.step, r, hq]
    refine ⟨r, hr, rfl, rfl, ?_, ?_⟩
    · intro e h3; rw [← l1 e h3]; exact Function.update_of_ne (fun h4 => nw (by rw [← h4]; exact h3)) _ _
    · rw [← I.step r hr, st]; exact I.look _ _ h b1 p1 d1 l1

end conn

/-! ## The truncated triangles -/

/-- The window `W_t`: edges with both ends in `x ≥ 0`, `y ≥ 0`, `t ≤ x + y ≤ m`. -/
def Tri (t m : ℤ) : Edge → Prop := fun e => 0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ t ≤ e.1 + e.2.1 ∧ e.1 + e.2.1 < m

/-- No edge at this vertex is in the window. -/
def Clean (t m : ℤ) (v : Vertex) : Prop := ¬ (0 ≤ v.1 ∧ 0 ≤ v.2 ∧ t ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ m)

theorem square_free {t m a b : ℤ} (h1 : ¬ (0 ≤ a ∧ 0 ≤ b ∧ t ≤ a + b ∧ a + b < m))
    (h2 : ¬ (0 ≤ a ∧ 0 ≤ b+1 ∧ t ≤ a + (b+1) ∧ a + (b+1) < m))
    (h3 : ¬ (0 ≤ a+1 ∧ 0 ≤ b ∧ t ≤ a + 1 + b ∧ a + 1 + b < m)) :
    ∀ e, Square a b e → ¬ Tri t m e := by
  rintro e (rfl | rfl | rfl | rfl) <;> assumption

section tri
variable {c : ℤ → ℤ → ZMod 2} {F : State n → Prop} {t m : ℤ}

/-- At a clean vertex a right turn is possible except perhaps at one edge. -/
theorem conn_turn_clean (g : Good w) (I : Inv w c (Tri t m) F) (x y : ℤ) (h : Clean t m (x, y))
    (d : Dir) (ex : ¬ (x = -1 ∧ 0 ≤ y ∧ d = .E) ∧ ¬ (y = -1 ∧ 0 ≤ x ∧ d = .S)) :
    Conn w c (Tri t m) F ((x, y), d) ((x, y), d.cw) := by
  simp only [Clean] at h
  have T := fun a b he h1 h2 h3 =>
    conn_turn g I (x, y) d a b he (square_free (t := t) (m := m) h1 h2 h3)
  cases d <;> simp only [reduceCtorEq, and_false, and_true, not_false_eq_true, true_and] at ex
  · by_cases k : ¬ (0 ≤ x-1 ∧ 0 ≤ y-1 ∧ t ≤ x-1 + (y-1) ∧ x-1 + (y-1) < m) ∧ ¬ (0 ≤ x-1 ∧ 0 ≤ y-1+1 ∧ t ≤ x-1 + (y-1+1) ∧ x-1 + (y-1+1) < m) ∧
        ¬ (0 ≤ x-1+1 ∧ 0 ≤ y-1 ∧ t ≤ x-1+1 + (y-1) ∧ x-1+1 + (y-1) < m)
    · exact T (x-1) (y-1) (by simp [Square, edge]) k.1 k.2.1 k.2.2
    · exact T x (y-1) (by simp [Square, edge]) (by omega) (by omega) (by omega)
  · by_cases k : ¬ (0 ≤ x ∧ 0 ≤ y-1 ∧ t ≤ x + (y-1) ∧ x + (y-1) < m) ∧ ¬ (0 ≤ x ∧ 0 ≤ y-1+1 ∧ t ≤ x + (y-1+1) ∧ x + (y-1+1) < m) ∧
        ¬ (0 ≤ x+1 ∧ 0 ≤ y-1 ∧ t ≤ x+1 + (y-1) ∧ x+1 + (y-1) < m)
    · exact T x (y-1) (by simp [Square, edge]) k.1 k.2.1 k.2.2
    · exact T x y (by simp [Square, edge]) (by omega) (by omega) (by omega)
  · by_cases k : ¬ (0 ≤ x-1 ∧ 0 ≤ y ∧ t ≤ x-1 + (y) ∧ x-1 + (y) < m) ∧ ¬ (0 ≤ x-1 ∧ 0 ≤ y+1 ∧ t ≤ x-1 + (y+1) ∧ x-1 + (y+1) < m) ∧
        ¬ (0 ≤ x-1+1 ∧ 0 ≤ y ∧ t ≤ x-1+1 + (y) ∧ x-1+1 + (y) < m)
    · exact T (x-1) y (by simp [Square, edge]) k.1 k.2.1 k.2.2
    · exact T x y (by simp [Square, edge]) (by omega) (by omega) (by omega)
  · by_cases k : ¬ (0 ≤ x-1 ∧ 0 ≤ y-1 ∧ t ≤ x-1 + (y-1) ∧ x-1 + (y-1) < m) ∧ ¬ (0 ≤ x-1 ∧ 0 ≤ y-1+1 ∧ t ≤ x-1 + (y-1+1) ∧ x-1 + (y-1+1) < m) ∧
        ¬ (0 ≤ x-1+1 ∧ 0 ≤ y-1 ∧ t ≤ x-1+1 + (y-1) ∧ x-1+1 + (y-1) < m)
    · exact T (x-1) (y-1) (by simp [Square, edge]) k.1 k.2.1 k.2.2
    · exact T (x-1) y (by simp [Square, edge]) (by omega) (by omega) (by omega)

theorem clean_poses (g : Good w) (I : Inv w c (Tri t m) F) (v : Vertex) (h : Clean t m v)
    (d : Dir) : Conn w c (Tri t m) F (v, d) (v, .N) := by
  obtain ⟨x, y⟩ := v
  have T := conn_turn_clean g I x y h
  by_cases h1 : x = -1 ∧ 0 ≤ y
  · have S := T .S (by simp; omega)
    have W := T .W (by simp)
    have N := T .N (by simp)
    cases d
    · exact Conn.refl _
    · exact N.symm
    · exact S.trans W
    · exact W
  · by_cases h2 : y = -1 ∧ 0 ≤ x
    · have E := T .E (by simp; omega)
      have W := T .W (by simp)
      have N := T .N (by simp)
      cases d
      · exact Conn.refl _
      · exact N.symm
      · exact (N.trans E).symm
      · exact W
    · have E := T .E (by simp; omega)
      have S := T .S (by simp; omega)
      have W := T .W (by simp)
      cases d
      · exact Conn.refl _
      · exact E.trans (S.trans W)
      · exact S.trans W
      · exact W

theorem clean_go (g : Good w) (I : Inv w c (Tri t m) F) (v : Vertex) (d : Dir)
    (h : Clean t m v) (h' : Clean t m (go v d)) :
    Conn w c (Tri t m) F (v, .N) (go v d, .N) := by
  have fr : ¬ Tri t m (edge v d) := by
    obtain ⟨x, y⟩ := v
    cases d <;> simp only [Tri, Clean, edge, go] at * <;> omega
  exact (clean_poses g I v h d).symm.trans ((conn_cross g I v d fr).trans (clean_poses g I _ h' _))

theorem clean_hor (g : Good w) (I : Inv w c (Tri t m) F) (y : ℤ) (k : ℕ) : ∀ x : ℤ,
    (∀ i : ℤ, x ≤ i → i ≤ x + k → Clean t m (i, y)) →
    Conn w c (Tri t m) F ((x, y), .N) ((x + k, y), .N) := by
  induction k with
  | zero => intro x _; simpa using Conn.refl _
  | succ k ih =>
    intro x h
    have a := ih x (fun i h1 h2 => h i h1 (by push_cast; omega))
    have b := clean_go g I (x+k, y) .E (h _ (by omega) (by push_cast; omega))
      (h _ (by omega) (by push_cast; omega))
    have := a.trans b
    simpa [go, add_assoc] using this

theorem clean_ver (g : Good w) (I : Inv w c (Tri t m) F) (x : ℤ) (k : ℕ) : ∀ y : ℤ,
    (∀ i : ℤ, y ≤ i → i ≤ y + k → Clean t m (x, i)) →
    Conn w c (Tri t m) F ((x, y), .N) ((x, y + k), .N) := by
  induction k with
  | zero => intro x _; simpa using Conn.refl _
  | succ k ih =>
    intro y h
    have a := ih y (fun i h1 h2 => h i h1 (by push_cast; omega))
    have b := clean_go g I (x, y+k) .S (h _ (by omega) (by push_cast; omega))
      (h _ (by omega) (by push_cast; omega))
    have := a.trans b
    simpa [go, add_assoc] using this

theorem clean_row (g : Good w) (I : Inv w c (Tri t m) F) (y x x' : ℤ)
    (h : ∀ i, min x x' ≤ i → i ≤ max x x' → Clean t m (i, y)) :
    Conn w c (Tri t m) F ((x, y), .N) ((x', y), .N) := by
  rcases le_total x x' with l | l
  · have := clean_hor g I y (x'-x).toNat x (fun i h1 h2 => h i (by omega) (by omega))
    rwa [show x + ((x'-x).toNat : ℤ) = x' by omega] at this
  · have := clean_hor g I y (x-x').toNat x' (fun i h1 h2 => h i (by omega) (by omega))
    rw [show x' + ((x-x').toNat : ℤ) = x by omega] at this
    exact this.symm

theorem clean_col (g : Good w) (I : Inv w c (Tri t m) F) (x y y' : ℤ)
    (h : ∀ i, min y y' ≤ i → i ≤ max y y' → Clean t m (x, i)) :
    Conn w c (Tri t m) F ((x, y), .N) ((x, y'), .N) := by
  rcases le_total y y' with l | l
  · have := clean_ver g I x (y'-y).toNat y (fun i h1 h2 => h i (by omega) (by omega))
    rwa [show y + ((y'-y).toNat : ℤ) = y' by omega] at this
  · have := clean_ver g I x (y-y').toNat y' (fun i h1 h2 => h i (by omega) (by omega))
    rw [show y' + ((y-y').toNat : ℤ) = y by omega] at this
    exact this.symm

theorem clean_base (g : Good w) (I : Inv w c (Tri t m) F) (v : Vertex) (h : Clean t m v) :
    Conn w c (Tri t m) F (v, .N) ((-1, -1), .N) := by
  obtain ⟨x, y⟩ := v
  simp only [Clean] at h
  have base : ∀ x, Conn w c (Tri t m) F ((x, -1), .N) ((-1, -1), .N) := fun x =>
    clean_row g I (-1) x (-1) (fun i _ _ => by simp only [Clean]; omega)
  by_cases h1 : x < 0
  · exact (clean_col g I x y (-1) (fun i _ _ => by simp only [Clean]; omega)).trans (base _)
  by_cases h2 : y < 0
  · exact (clean_row g I y x (-1) (fun i _ _ => by simp only [Clean]; omega)).trans
      ((clean_col g I (-1) y (-1) (fun i _ _ => by simp only [Clean]; omega)))
  by_cases h3 : x + y < t
  · exact (clean_row g I y x (-1) (fun i _ _ => by simp only [Clean]; omega)).trans
      ((clean_col g I (-1) y (-1) (fun i _ _ => by simp only [Clean]; omega)))
  · exact (clean_row g I y x (max x (m+1)) (fun i _ _ => by simp only [Clean]; omega)).trans
      ((clean_col g I _ y (-1) (fun i _ _ => by simp only [Clean]; omega)).trans (base _))

/-- The edge about to be read, or the one just counterclockwise of it, is outside the window. -/
def Bd (t m : ℤ) (v : Vertex) (d : Dir) : Prop := ¬ Tri t m (edge v d) ∨ ¬ Tri t m (edge v d.ccw)

theorem bd_base (g : Good w) (I : Inv w c (Tri t m) F) (v : Vertex) (d : Dir) (h : Bd t m v d) :
    Conn w c (Tri t m) F (v, d) ((-1, -1), .N) := by
  have free : ∀ v d, ¬ Tri t m (edge v d) → Conn w c (Tri t m) F (v, d) ((-1, -1), .N) := by
    intro v d h
    by_cases h1 : Clean t m v
    · exact (clean_poses g I v h1 d).trans (clean_base g I v h1)
    · have h2 : Clean t m (go v d) := by
        obtain ⟨x, y⟩ := v
        cases d <;> simp only [Tri, Clean, edge, go] at * <;> omega
      exact (conn_cross g I v d h).trans ((clean_poses g I _ h2 _).trans (clean_base g I _ h2))
  rcases h with h | h
  · exact free v d h
  · have e1 : edge (go v d.ccw) d.cw = edge v d.ccw := by
      have := edge_back v d.ccw
      rwa [show d.ccw.ccw.ccw = d.cw by cases d <;> rfl] at this
    have e2 : go (go v d.ccw) d.cw = v := by
      have := go_back v d.ccw
      rwa [show d.ccw.ccw.ccw = d.cw by cases d <;> rfl] at this
    have := conn_cross g I (go v d.ccw) d.cw (by rwa [e1])
    rw [e2, cw_ccw] at this
    exact this.symm.trans (free _ _ (by rwa [e1]))

/-- Step 1 of the written proof: any pose next to a free edge can be moved to any other. -/
theorem move_pose (g : Good w) (I : Inv w c (Tri t m) F) (s : State n) (h : Bal w c s)
    (b : Bd t m s.pos s.dir) (v : Vertex) (d : Dir) (b' : Bd t m v d) :
    ∃ s', Bal w c s' ∧ s'.pos = v ∧ s'.dir = d ∧ (∀ e, Tri t m e → s'.phase e = s.phase e) ∧
      F s' = F s :=
  ((bd_base g I _ _ b).trans (bd_base g I v d b').symm).1 s h rfl rfl

/-- For poses next to a free edge, `F` depends on the window phases alone. -/
theorem outer (g : Good w) (I : Inv w c (Tri t m) F) (s s' : State n) (h : Bal w c s)
    (h' : Bal w c s') (b : Bd t m s.pos s.dir) (b' : Bd t m s'.pos s'.dir)
    (a : ∀ e, Tri t m e → s'.phase e = s.phase e) : F s' = F s := by
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := move_pose g I s h b s'.pos s'.dir b'
  rw [← r5]
  exact I.look r s' r1 h' r2.symm r3.symm (fun e he => (a e he).trans (r4 e he).symm)

end tri
end I55
