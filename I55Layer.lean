module

public import I55Board
public import I55Run
@[expose] public section

/-! # The outer layer of a window: residues, and how freely its phases can be chosen

The layer of `W_t` is the zigzag of edges `sE t 0, …, sE t (2t+1)`. Even places are the edges going
south from the diagonal `x + y = t`, and odd places the ones going east. Place `c` and place `c+1`
share a vertex, the *gate* `c`. Gate letters are `R` for even `c` and `L` for odd `c`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace I55

variable {n : ℕ} [NeZero n] {w : ZMod n → Letter}

/-- The edge at place `c` of the layer. -/
def sE (t c : ℤ) : Edge := (c / 2, t - c / 2, decide (c % 2 = 0))

theorem sE_even (t i : ℤ) : sE t (2*i) = (i, t-i, true) := by simp [sE]
theorem sE_odd (t i : ℤ) : sE t (2*i+1) = (i, t-i, false) := by
  simp only [sE, Prod.mk.injEq, decide_eq_false_iff_not]; omega
theorem sE_inj {t c c' : ℤ} (h : sE t c = sE t c') : c = c' := by
  simp only [sE, Prod.mk.injEq, decide_eq_decide] at h; omega

theorem even_or_odd (c : ℤ) : (∃ i, c = 2*i) ∨ ∃ i, c = 2*i+1 := by
  rcases Int.emod_two_eq_zero_or_one c with h | h
  · exact Or.inl ⟨c/2, by omega⟩
  · exact Or.inr ⟨c/2, by omega⟩

theorem tri_sE {t m c : ℤ} (tm : t < m) : Tri t m (sE t c) ↔ 0 ≤ c ∧ c ≤ 2*t+1 := by
  simp only [Tri, sE]; omega
theorem inner_sE {t m c : ℤ} : ¬ Tri (t+1) m (sE t c) := by simp only [Tri, sE]; omega
theorem tri_split {t m : ℤ} {e : Edge} (h : Tri t m e) :
    Tri (t+1) m e ∨ ∃ c, 0 ≤ c ∧ c ≤ 2*t+1 ∧ e = sE t c := by
  obtain ⟨x, y, b⟩ := e
  simp only [Tri] at *
  by_cases h' : t + 1 ≤ x + y
  · left; omega
  · right
    cases b
    · exact ⟨2*x+1, by omega, by omega, by rw [sE_odd]; simp; omega⟩
    · exact ⟨2*x, by omega, by omega, by rw [sE_even]; simp; omega⟩
theorem tri_mono {t m : ℤ} {e : Edge} (h : Tri (t+1) m e) : Tri t m e := by
  simp only [Tri] at *; omega

/-- The phase at place `c`. -/
def sh (t : ℤ) (s : State n) (c : ℤ) : ZMod n := s.phase (sE t c)

/-- The letter that uses gate `c`. -/
def gl (c : ℤ) : Letter := if c % 2 = 0 then .R else .L

theorem gl_even (i : ℤ) : gl (2*i) = .R := by simp [gl]
theorem gl_odd (i : ℤ) : gl (2*i+1) = .L := by simp [gl]
theorem gl_pred {l : Letter} {c : ℤ} : l = gl (c-1) ↔ l ≠ gl c := by
  rcases even_or_odd c with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [gl_even, show 2*i-1 = 2*(i-1)+1 by ring, gl_odd]; cases l <;> simp
  · rw [gl_odd, show 2*i+1-1 = 2*i by ring, gl_even]; cases l <;> simp
theorem gl_succ {l : Letter} {c : ℤ} : l = gl c ↔ l ≠ gl (c+1) := by
  have := gl_pred (l := l) (c := c+1); rwa [add_sub_cancel_right] at this

abbrev Res (w : ZMod n → Letter) := (ℤ → ZMod (count w .R n)) × (ℤ → ZMod (count w .L n))

/-- The residues of the layer: `δ` in the first part and `γ` in the second. -/
def res (w : ZMod n → Letter) (t : ℤ) (s : State n) : Res w :=
  (fun i => if 0 ≤ i ∧ i ≤ t then clock w .R (sh t s (2*i+1)) - clock w .R (sh t s (2*i)) else 0,
   fun j => if 1 ≤ j ∧ j ≤ t then clock w .L (sh t s (2*j)) - clock w .L (sh t s (2*j-1)) else 0)

/-- The unit vector of gate `c`, zero for gates that do not exist. -/
def G (w : ZMod n → Letter) (t c : ℤ) : Res w :=
  if c % 2 = 0 then (fun i => if 0 ≤ i ∧ i ≤ t ∧ c = 2*i then 1 else 0, 0)
  else (0, fun j => if 1 ≤ j ∧ j ≤ t ∧ c = 2*j-1 then 1 else 0)

theorem res_congr {t : ℤ} {s s' : State n} (h : ∀ c, 0 ≤ c → c ≤ 2*t+1 → sh t s' c = sh t s c) :
    res w t s' = res w t s := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [res]; split
    · rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]
    · rfl
  · simp only [res]; split
    · rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]
    · rfl

/-- How one read at place `c` with letter `l` changes the residues. -/
def dr (w : ZMod n → Letter) (t c : ℤ) (l : Letter) : Res w := if l = gl c then - G w t c else G w t (c-1)

theorem dr_fst (t c : ℤ) (l : Letter) (j : ℤ) : (dr w t c l).1 j = if 0 ≤ j ∧ j ≤ t then
    (if 2*j+1 = c ∧ l = .R then 1 else 0) - (if 2*j = c ∧ l = .R then 1 else 0) else 0 := by
  rcases even_or_odd c with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> cases l <;>
    simp only [dr, G, gl_even, gl_odd, reduceCtorEq, ite_true, ite_false, Prod.fst_neg,
      Pi.neg_apply, and_true, and_false, sub_zero] <;>
    split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> first | omega | simp

theorem dr_snd (t c : ℤ) (l : Letter) (j : ℤ) : (dr w t c l).2 j = if 1 ≤ j ∧ j ≤ t then
    (if 2*j = c ∧ l = .L then 1 else 0) - (if 2*j-1 = c ∧ l = .L then 1 else 0) else 0 := by
  rcases even_or_odd c with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> cases l <;>
    simp only [dr, G, gl_even, gl_odd, reduceCtorEq, ite_true, ite_false, Prod.snd_neg,
      Pi.neg_apply, and_true, and_false, sub_zero] <;>
    split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> first | omega | simp

theorem res_step {t : ℤ} {s s' : State n} {c : ℤ} (hc : 0 ≤ c ∧ c ≤ 2*t+1)
    (h : ∀ c', 0 ≤ c' → c' ≤ 2*t+1 → sh t s' c' = sh t s c' + if c' = c then 1 else 0) :
    res w t s' = res w t s + dr w t c (w (sh t s c)) := by
  have K : ∀ l c', 0 ≤ c' → c' ≤ 2*t+1 → clock w l (sh t s' c') =
      clock w l (sh t s c') + if c' = c ∧ w (sh t s c) = l then 1 else 0 := by
    intro l c' h1 h2
    rw [h c' h1 h2]
    by_cases e : c' = c
    · subst e; simp [clock_succ]
    · simp [e]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rw [Prod.fst_add, Pi.add_apply, dr_fst]
    simp only [res]
    by_cases hj : 0 ≤ j ∧ j ≤ t
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, K _ _ (by omega) (by omega), K _ _ (by omega) (by omega)]; ring
    · simp only [hj, ite_false, add_zero]
  · rw [Prod.snd_add, Pi.add_apply, dr_snd]
    simp only [res]
    by_cases hj : 1 ≤ j ∧ j ≤ t
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, K _ _ (by omega) (by omega), K _ _ (by omega) (by omega)]; ring
    · simp only [hj, ite_false, add_zero]

section layer
variable {c : ℤ → ℤ → ZMod 2} {F : State n → Prop} {t m : ℤ}

/-- `s'` has the same inner phases and the same `F` as `s`, and is a charge state. -/
structure Q (w : ZMod n → Letter) (c : ℤ → ℤ → ZMod 2) (t m : ℤ) (F : State n → Prop)
    (s s' : State n) : Prop where
  bal : Bal w c s'
  inner : ∀ e, Tri (t+1) m e → s'.phase e = s.phase e
  F : F s' = F s

theorem Q.trans {s r q : State n} (a : Q w c t m F s r) (b : Q w c t m F r q) : Q w c t m F s q :=
  ⟨b.bal, fun e he => (b.inner e he).trans (a.inner e he), b.F.trans a.F⟩

/-- One ant step that reads place `k` of the layer. -/
theorem shell_step (g : Good w) (I : Inv w c (Tri t m) F) {s : State n} (h : Bal w c s) {k : ℤ}
    (hk : 0 ≤ k ∧ k ≤ 2*t+1) (hr : read s = sE t k) : Q w c t m F s (step w s) ∧
      (∀ k', sh t (step w s) k' = sh t s k' + if k' = k then 1 else 0) ∧
      res w t (step w s) = res w t s + dr w t k (w (sh t s k)) := by
  have a : ∀ k', sh t (step w s) k' = sh t s k' + if k' = k then 1 else 0 := by
    intro k'
    by_cases e : k' = k
    · subst e; simp only [sh, ← hr, step_phase_read, ite_true]
    · simp only [sh, e, ite_false, add_zero]
      exact step_phase_ne s (fun h => e (sE_inj (h.trans hr)))
  refine ⟨⟨h.step g, fun e he => step_phase_ne s ?_, I.step s h⟩, a, res_step hk fun k' _ _ => a k'⟩
  rintro rfl; rw [hr] at he; exact inner_sE he

theorem walk_R {s : State n} {v : Vertex} {d : Dir} {k : ℤ} (hv : s.pos = v) (hd : s.dir = d)
    (hr : read s = sE t k) (l : w (sh t s k) = .R) :
    (step w s).pos = v ∧ (step w s).dir = d.cw := by
  have := step_R (w := w) (s := s) (by rw [hr]; exact l); rwa [hv, hd] at this
theorem walk_L {s : State n} {v : Vertex} {d : Dir} {k : ℤ} (hv : s.pos = v) (hd : s.dir = d)
    (hr : read s = sE t k) (l : w (sh t s k) = .L) :
    (step w s).pos = go v d ∧ (step w s).dir = d.ccw := by
  have := step_L (w := w) (s := s) (by rw [hr]; exact l); rwa [hv, hd] at this

theorem read_eq {s : State n} {v : Vertex} {d : Dir} (hv : s.pos = v) (hd : s.dir = d) :
    read s = edge v d := by unfold read; rw [hv, hd]

/-- Pose, at the vertex shared by places `k-1` and `k`, about to read place `k`
(the one from which reading moves up the layer). -/
def up (t k : ℤ) : Vertex × Dir :=
  if k % 2 = 0 then ((k/2, t+1-k/2), .N) else ((k/2, t-k/2), .E)

theorem up_even (t i : ℤ) : up t (2*i) = ((i, t+1-i), .N) := by simp [up]
theorem up_odd (t i : ℤ) : up t (2*i+1) = ((i, t-i), .E) := by
  have : (2*i+1)/2 = i := by omega
  simp [up, this]

/-- Same class: also next to a free edge, with the same residues. -/
structure Cl (w : ZMod n → Letter) (c : ℤ → ℤ → ZMod 2) (t m : ℤ) (F : State n → Prop)
    (s s' : State n) : Prop extends Q w c t m F s s' where
  bd : Bd t m s'.pos s'.dir
  res : res w t s' = res w t s

theorem Cl.trans {s r q : State n} (a : Cl w c t m F s r) (b : Cl w c t m F r q) :
    Cl w c t m F s q := ⟨a.toQ.trans b.toQ, b.bd, b.res.trans a.res⟩

theorem to_pose (g : Good w) (I : Inv w c (Tri t m) F) (tm : t < m) {s : State n} (h : Bal w c s)
    (b : Bd t m s.pos s.dir) (v : Vertex) (d : Dir) (b' : Bd t m v d) :
    ∃ s', Cl w c t m F s s' ∧ s'.pos = v ∧ s'.dir = d ∧
      ∀ k, 0 ≤ k → k ≤ 2*t+1 → sh t s' k = sh t s k := by
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := move_pose g I s h b v d b'
  have a : ∀ k, 0 ≤ k → k ≤ 2*t+1 → sh t r k = sh t s k := fun k h1 h2 =>
    r4 _ ((tri_sE tm).mpr ⟨h1, h2⟩)
  exact ⟨r, ⟨⟨r1, fun e he => r4 e (tri_mono he), r5⟩, by rwa [r2, r3], res_congr a⟩, r2, r3, a⟩

theorem bd_u (i : ℤ) : Bd t m (i, t-i) .E := by simp only [Bd, Tri, edge, Dir.ccw]; omega

/-- Two places joined by a gate both show its letter: an excursion advances both. -/
theorem pair_move (g : Good w) (I : Inv w c (Tri t m) F) (tm : t < m) {s : State n}
    (h : Bal w c s) (b : Bd t m s.pos s.dir) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < 2*t+1)
    (l0 : w (sh t s k) = gl k) (l1 : w (sh t s (k+1)) = gl k) :
    ∃ s', Cl w c t m F s s' ∧ sh t s' k = sh t s k + 1 ∧
      ∀ j, 0 ≤ j → j < k → sh t s' j = sh t s j := by
  rcases even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [gl_even] at l0 l1
    obtain ⟨r, rc, rp, rd, rs⟩ := to_pose g I tm h b (i, t-i) .E (bd_u i)
    have e1 : read r = sE t (2*i+1) := by rw [read_eq rp rd, sE_odd]; rfl
    rw [← rs _ h0 (by omega)] at l0; rw [← rs _ (by omega) (by omega)] at l1
    obtain ⟨q1, s1, d1⟩ := shell_step g I rc.bal (k := 2*i+1) (by omega) e1
    obtain ⟨p1, p1'⟩ := walk_R rp rd e1 l1
    have e2 : read (step w r) = sE t (2*i) := by rw [read_eq p1 p1', sE_even]; rfl
    have l0' : w (sh t (step w r) (2*i)) = .R := by rw [s1]; simpa using l0
    obtain ⟨q2, s2, d2⟩ := shell_step g I q1.bal (k := 2*i) (by omega) e2
    obtain ⟨p2, p2'⟩ := walk_R p1 p1' e2 l0'
    refine ⟨_, ⟨(rc.toQ.trans q1).trans q2, ?_, ?_⟩, ?_, ?_⟩
    · rw [p2, p2']; simp only [Bd, Tri, edge, Dir.cw, Dir.ccw]; omega
    · rw [d2, d1, l1, l0', rc.res]; simp [dr, gl_even, gl_odd]
    · rw [s2, s1, rs _ h0 (by omega)]; simp
    · intro j j0 j1
      rw [s2, s1, rs _ j0 (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · rw [gl_odd] at l0 l1
    rw [show 2*i+1+1 = 2*(i+1) by ring] at l1
    obtain ⟨r, rc, rp, rd, rs⟩ := to_pose g I tm h b (i, t-i) .E (bd_u i)
    have e1 : read r = sE t (2*i+1) := by rw [read_eq rp rd, sE_odd]; rfl
    rw [← rs _ h0 (by omega)] at l0; rw [← rs _ (by omega) (by omega)] at l1
    obtain ⟨q1, s1, d1⟩ := shell_step g I rc.bal (k := 2*i+1) (by omega) e1
    obtain ⟨p1, p1'⟩ := walk_L rp rd e1 l0
    have e2 : read (step w r) = sE t (2*(i+1)) := by
      rw [read_eq p1 p1', sE_even]; simp [edge, go, Dir.ccw]; omega
    have l1' : w (sh t (step w r) (2*(i+1))) = .L := by
      rw [s1, ite_eq_right (by omega)]; simpa using l1
    obtain ⟨q2, s2, d2⟩ := shell_step g I q1.bal (k := 2*(i+1)) (by omega) e2
    obtain ⟨p2, p2'⟩ := walk_L p1 p1' e2 l1'
    refine ⟨_, ⟨(rc.toQ.trans q1).trans q2, ?_, ?_⟩, ?_, ?_⟩
    · rw [p2, p2']; simp [Bd, Tri, edge, go, Dir.ccw]; omega
    · rw [d2, d1, l1', l0, rc.res]
      simp [dr, gl_even, gl_odd, show 2*(i+1)-1 = 2*i+1 by ring]
    · rw [s2, s1, rs _ h0 (by omega), ite_eq_right (c := 2*i+1 = 2*(i+1)) (by omega)]; simp
    · intro j j0 j1
      rw [s2, s1, rs _ j0 (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- The last place can advance alone on its free letter. -/
theorem end_move (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m) {s : State n}
    (h : Bal w c s) (b : Bd t m s.pos s.dir) (l : w (sh t s (2*t+1)) = .L) :
    ∃ s', Cl w c t m F s s' ∧ sh t s' (2*t+1) = sh t s (2*t+1) + 1 ∧
      ∀ j, 0 ≤ j → j < 2*t+1 → sh t s' j = sh t s j := by
  obtain ⟨r, rc, rp, rd, rs⟩ := to_pose g I tm h b (t, t-t) .E (by simp [Bd, Tri, edge, Dir.ccw])
  have e1 : read r = sE t (2*t+1) := by rw [read_eq rp rd, sE_odd]; rfl
  rw [← rs _ (by omega) (by omega)] at l
  obtain ⟨q1, s1, d1⟩ := shell_step g I rc.bal (k := 2*t+1) (by omega) e1
  obtain ⟨p1, p1'⟩ := walk_L rp rd e1 l
  refine ⟨_, ⟨rc.toQ.trans q1, ?_, ?_⟩, ?_, ?_⟩
  · rw [p1, p1']; simp [Bd, Tri, edge, go, Dir.ccw]
  · rw [d1, l, rc.res]
    have : G w t (2*t+1) = 0 := by
      simp only [G]; rw [ite_eq_right (by omega)]
      refine Prod.ext rfl (funext fun j => ?_); simp; omega
    simp [dr, gl_odd, this]
  · rw [s1, rs _ (by omega) (by omega)]; simp
  · intro j j0 j1; rw [s1, rs _ j0 (by omega), ite_eq_right (by omega)]; simp

/-- The first place can advance alone on its free letter. -/
theorem start_move (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m) {s : State n}
    (h : Bal w c s) (b : Bd t m s.pos s.dir) (l : w (sh t s 0) = .L) :
    ∃ s', Cl w c t m F s s' ∧ sh t s' 0 = sh t s 0 + 1 := by
  obtain ⟨r, rc, rp, rd, rs⟩ := to_pose g I tm h b (0, t+1) .N (by simp [Bd, Tri, edge, Dir.ccw])
  have e1 : read r = sE t 0 := by rw [read_eq rp rd]; simp [sE, edge]
  rw [← rs _ (by omega) (by omega)] at l
  obtain ⟨q1, s1, d1⟩ := shell_step g I rc.bal (k := 0) (by omega) e1
  obtain ⟨p1, p1'⟩ := walk_L rp rd e1 l
  refine ⟨_, ⟨rc.toQ.trans q1, ?_, ?_⟩, ?_⟩
  · rw [p1, p1']; simp [Bd, Tri, edge, go, Dir.ccw]
  · rw [d1, l, rc.res]
    have : G w t (-1) = 0 := by
      simp only [G]; rw [ite_eq_right (by omega)]
      refine Prod.ext rfl (funext fun j => ?_); simp; omega
    simp [dr, gl, this]
  · rw [s1, rs _ (by omega) (by omega)]; simp

/-- A place showing the letter of the gate above it can advance without changing lower places. -/
theorem advance (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m) (d : ℕ) :
    ∀ k, 0 ≤ k → k + d = 2*t+1 → ∀ s : State n, Bal w c s → Bd t m s.pos s.dir →
      w (sh t s k) = gl k → ∃ s', Cl w c t m F s s' ∧ sh t s' k = sh t s k + 1 ∧
        ∀ j, 0 ≤ j → j < k → sh t s' j = sh t s j := by
  induction d with
  | zero =>
    intro k h0 h1 s h b l
    obtain rfl : k = 2*t+1 := by simpa using h1
    exact end_move g I t0 tm h b (by rwa [gl_odd] at l)
  | succ d ih =>
    intro k h0 h1 s h b l
    push_cast at h1
    obtain ⟨q, ⟨r, r1, r2, r3⟩, hq⟩ := reach (w := w)
      (P := fun q => ∃ r, Cl w c t m F s r ∧ sh t r (k+1) = q ∧
        ∀ j, 0 ≤ j → j < k+1 → sh t r j = sh t s j) (gl (k+1))
      (by obtain ⟨p, hp⟩ := exists_R g; obtain ⟨q, hq, _⟩ := exists_L g 0
          rcases gl (k+1) with _ | _
          · exact ⟨q, by simp [hq]⟩
          · exact ⟨p, by simp [hp]⟩)
      (by rintro _ ⟨r, r1, rfl, r3⟩ hl
          obtain ⟨r', a1, a2, a3⟩ := ih (k+1) (by omega) (by omega) r r1.bal r1.bd hl
          exact ⟨r', r1.trans a1, a2, fun j j0 j1 => (a3 j j0 j1).trans (r3 j j0 j1)⟩)
      (sh t s (k+1)) ⟨s, ⟨⟨h, fun _ _ => rfl, rfl⟩, b, rfl⟩, rfl, fun _ _ _ => rfl⟩
    obtain ⟨s', a1, a2, a3⟩ := pair_move g I tm r1.bal r1.bd h0 (by omega)
      (by rw [r3 k h0 (by omega)]; exact l) (by rw [r2]; exact gl_succ.mpr hq)
    exact ⟨s', r1.trans a1, by rw [a2, r3 k h0 (by omega)],
      fun j j0 j1 => (a3 j j0 j1).trans (r3 j j0 (by omega))⟩

/-- Every class contains a state with phase 0 at the first place and, at every later place `k`,
the letter of the gate below it. -/
theorem normal (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m) (s : State n)
    (h : Bal w c s) (b : Bd t m s.pos s.dir) : ∃ s', Cl w c t m F s s' ∧ sh t s' 0 = 0 ∧
      ∀ k, 0 < k → k ≤ 2*t+1 → w (sh t s' k) = gl (k-1) := by
  have self : Cl w c t m F s s := ⟨⟨h, fun _ _ => rfl, rfl⟩, b, rfl⟩
  have first : ∃ r, Cl w c t m F s r ∧ sh t r 0 = 0 := by
    refine reach_all (P := fun q => ∃ r, Cl w c t m F s r ∧ sh t r 0 = q) ?_ _ ⟨s, self, rfl⟩ 0
    rintro _ ⟨r, r1, rfl⟩
    rcases l : w (sh t r 0) with _ | _
    · obtain ⟨r', a1, a2, _⟩ := advance g I t0 tm (2*t+1).toNat 0 le_rfl (by omega) r r1.bal r1.bd
        (by rw [l]; rfl)
      exact ⟨r', r1.trans a1, a2⟩
    · obtain ⟨r', a1, a2⟩ := start_move g I t0 tm r1.bal r1.bd l
      exact ⟨r', r1.trans a1, a2⟩
  have : ∀ N : ℕ, (N : ℤ) ≤ 2*t+1 → ∃ s', Cl w c t m F s s' ∧ sh t s' 0 = 0 ∧
      ∀ k : ℤ, 0 < k → k ≤ N → w (sh t s' k) = gl (k-1) := by
    intro N
    induction N with
    | zero => intro _; obtain ⟨r, r1, r2⟩ := first; exact ⟨r, r1, r2, fun k h1 h2 => by simp at h2; omega⟩
    | succ N ih =>
      intro hN; push_cast at hN
      obtain ⟨r, r1, r2, r3⟩ := ih (by omega)
      obtain ⟨q, ⟨r', a1, a2, a3⟩, hq⟩ := reach (w := w)
        (P := fun q => ∃ r', Cl w c t m F r r' ∧ sh t r' (N+1) = q ∧
          ∀ j, 0 ≤ j → j < (N:ℤ)+1 → sh t r' j = sh t r j) (gl (N+1))
        (by obtain ⟨p, hp⟩ := exists_R g; obtain ⟨q, hq, _⟩ := exists_L g 0
            rcases gl ((N:ℤ)+1) with _ | _
            · exact ⟨q, by simp [hq]⟩
            · exact ⟨p, by simp [hp]⟩)
        (by rintro _ ⟨r', a1, rfl, a3⟩ hl
            obtain ⟨r'', b1, b2, b3⟩ := advance g I t0 tm (2*t+1-(N+1)).toNat (N+1) (by omega)
              (by omega) r' a1.bal a1.bd hl
            exact ⟨r'', a1.trans b1, b2, fun j j0 j1 => (b3 j j0 j1).trans (a3 j j0 j1)⟩)
        (sh t r (N+1)) ⟨r, ⟨⟨r1.bal, fun _ _ => rfl, rfl⟩, r1.bd, rfl⟩, rfl, fun _ _ _ => rfl⟩
      refine ⟨r', r1.trans a1, by rw [a3 0 le_rfl (by omega), r2], fun k h1 h2 => ?_⟩
      push_cast at h2
      by_cases e : k = N+1
      · rw [e, a2]; exact gl_pred.mpr hq
      · rw [a3 k h1.le (by omega)]; exact r3 k h1 (by omega)
  obtain ⟨s', a, b, d⟩ := this (2*t+1).toNat (by omega)
  exact ⟨s', a, b, fun k h1 h2 => d k h1 (by omega)⟩

/-- The residue equation at one gate. -/
def Gate (r : Res w) (k : ℤ) (p q : ZMod n) : Prop :=
  if k % 2 = 0 then clock w .R q - clock w .R p = r.1 (k/2)
  else clock w .L q - clock w .L p = r.2 ((k+1)/2)

theorem gate_res (s : State n) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < 2*t+1) :
    Gate (res w t s) k (sh t s k) (sh t s (k+1)) := by
  rcases even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have : 0 ≤ i ∧ i ≤ t := by omega
    simp [Gate, res, this]
  · have : 1 ≤ i+1 ∧ i+1 ≤ t := by omega
    have e : (2*i+1+1)/2 = i+1 := by omega
    simp [Gate, res, this, e, show 2*(i+1) = 2*i+1+1 by ring]

theorem gate_unique {r : Res w} {k : ℤ} {p q q' : ZMod n} (h : Gate r k p q) (h' : Gate r k p q')
    (l : w q = gl k) (l' : w q' = gl k) : q = q' := by
  unfold Gate gl at *
  split at h
  · next e => rw [ite_eq_left e] at h' l l'; exact phase_unique w .R l l' (by linear_combination h - h')
  · next e => rw [ite_eq_right e] at h' l l'; exact phase_unique w .L l l' (by linear_combination h - h')

/-- Given the inner phases, `F` depends on the layer only through the
residues. -/
theorem only_res (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m) {s s' : State n}
    (h : Bal w c s) (h' : Bal w c s') (b : Bd t m s.pos s.dir) (b' : Bd t m s'.pos s'.dir)
    (a : ∀ e, Tri (t+1) m e → s'.phase e = s.phase e) (r : res w t s' = res w t s) :
    F s' = F s := by
  obtain ⟨p, p1, p2, p3⟩ := normal g I t0 tm s h b
  obtain ⟨q, q1, q2, q3⟩ := normal g I t0 tm s' h' b'
  have same : ∀ N : ℕ, (N : ℤ) ≤ 2*t+1 → sh t q N = sh t p N := by
    intro N
    induction N with
    | zero => intro _; simp [p2, q2]
    | succ N ih =>
      intro hN; push_cast at hN ⊢
      have A := gate_res (w := w) (t := t) p (k := N) (by omega) (by omega)
      have B := gate_res (w := w) (t := t) q (k := N) (by omega) (by omega)
      rw [q1.res, r, ← p1.res, ih (by omega)] at B
      have l := p3 (N+1) (by omega) (by omega); have l' := q3 (N+1) (by omega) (by omega)
      rw [add_sub_cancel_right] at l l'
      exact gate_unique B A l' l
  rw [← p1.F, ← q1.F]
  refine outer g I p q p1.bal q1.bal p1.bd q1.bd (fun e he => ?_)
  rcases tri_split he with he | ⟨k, k0, k1, rfl⟩
  · rw [q1.inner e he, p1.inner e he, a e he]
  · have := same k.toNat (by omega)
    rwa [Int.toNat_of_nonneg k0] at this

end layer
end I55
