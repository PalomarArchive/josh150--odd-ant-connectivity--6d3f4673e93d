module

public import I55Phase
@[expose] public section

/-! # Runs: no endless run in a finite window, and trips -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter

namespace I55

variable {n : ℕ} [NeZero n] {w : ZMod n → Letter}

/-- The edge a state is about to read. -/
def read (s : State n) : Edge := edge s.pos s.dir

/-- Twice the south coordinate of an edge's midpoint. -/
def height (e : Edge) : ℤ := 2 * e.2.1 + if e.2.2 then 1 else 0

theorem step_phase_ne (s : State n) {e : Edge} (h : e ≠ read s) : (step w s).phase e = s.phase e := by
  simp only [step]; exact Function.update_of_ne h _ _
theorem step_phase_read (s : State n) : (step w s).phase (read s) = s.phase (read s) + 1 := by
  simp only [step, read]; exact Function.update_self _ _ _

theorem step_R {s : State n} (h : w (s.phase (read s)) = .R) :
    (step w s).pos = s.pos ∧ (step w s).dir = s.dir.cw := by
  unfold read at h; simp [step, h]
theorem step_L {s : State n} (h : w (s.phase (read s)) = .L) :
    (step w s).pos = go s.pos s.dir ∧ (step w s).dir = s.dir.ccw := by
  unfold read at h; simp [step, h]

/-- What precedes a read: the previous read was of the edge just counterclockwise of this one. -/
theorem read_before (s : State n) : read s = edge (step w s).pos (step w s).dir.ccw := by
  rcases h : w (s.phase (read s)) with _ | _
  · rw [(step_R h).1, (step_R h).2]; unfold read; cases s.dir <;> rfl
  · rw [(step_L h).1, (step_L h).2]; unfold read
    obtain ⟨p, ⟨x, y⟩, d⟩ := s; cases d <;> simp [edge, go, Dir.ccw]

/-- No endless sequence of reads stays inside a finite set of edges. The sequence may also jump,
but only from a pose facing west to one facing east, keeping the phases in the set. This covers
both unboundedness of the ant and the repeated trips of Step 5. -/
theorem no_endless (g : Good w) (W : Edge → Prop) (fin : {e | W e}.Finite) (s : ℕ → State n)
    (inW : ∀ k, W (read (s k)))
    (keep : ∀ k e, W e → (s (k+1)).phase e = (step w (s k)).phase e)
    (next : ∀ k, ((s (k+1)).pos = (step w (s k)).pos ∧ (s (k+1)).dir = (step w (s k)).dir) ∨
      ((step w (s k)).dir = .W ∧ (s (k+1)).dir = .E)) : False := by
  obtain ⟨h, ⟨N, hN⟩, least⟩ : ∃ h : ℤ, (∃ N, ∀ k ≥ N, height (read (s k)) ≤ h) ∧
      ∀ z, (∃ N, ∀ k ≥ N, height (read (s k)) ≤ z) → h ≤ z := by
    obtain ⟨B, hB⟩ := (fin.image height).bddAbove
    obtain ⟨b, hb⟩ := (fin.image height).bddBelow
    exact Int.exists_least_of_bdd
      ⟨b, fun z ⟨N, hN⟩ => (hb ⟨_, inW N, rfl⟩).trans (hN N le_rfl)⟩
      ⟨B, 0, fun k _ => hB ⟨_, inW k, rfl⟩⟩
  obtain ⟨e, eh, often⟩ : ∃ e, height e = h ∧ ∀ N, ∃ k ≥ N, read (s k) = e := by
    by_contra no
    push Not at no
    have : ∀ᶠ k in atTop, ∀ e ∈ {e | W e}, height e = h → read (s k) ≠ e := by
      rw [Filter.eventually_all_finite fin]
      intro e _
      by_cases he : height e = h
      · obtain ⟨M, hM⟩ := no e he
        exact eventually_atTop.mpr ⟨M, fun k hk _ => hM k hk⟩
      · exact Eventually.of_forall fun k h' => absurd h' he
    obtain ⟨M, hM⟩ := eventually_atTop.mp this
    have := least (h-1) ⟨max M N, fun k hk => by
      have a := hN k (le_of_max_le_right hk)
      have b : height (read (s k)) ≠ h := fun h' =>
        hM k (le_of_max_le_left hk) _ (inW k) h' rfl
      omega⟩
    omega
  -- All late reads of `e` show the same letter.
  obtain ⟨l, hl⟩ : ∃ l : Letter, ∀ k ≥ N + 1, read (s k) = e → w ((s k).phase e) = l := by
    obtain ⟨x, y, b⟩ := e
    refine ⟨if b then .R else .L, ?_⟩
    intro k hk hr
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have before := hN j (by omega)
    have after := hN (j+2) (by omega)
    have nx := next j
    have nx' := next (j+1)
    rw [read_before (w := w)] at before
    have hp : s (j+1) = ⟨(s (j+1)).phase, (s (j+1)).pos, (s (j+1)).dir⟩ := rfl
    rcases hpos : (s (j+1)).pos with ⟨x', y'⟩
    by_contra no
    cases b
    · have no : w ((s (j+1)).phase (read (s (j+1)))) = .R := by
        rw [hr]; revert no; cases w ((s (j+1)).phase (x, y, false)) <;> simp
      obtain ⟨p1, p2⟩ := step_R no
      have aft : (s (j+1+1)).pos = (x', y') ∧ (s (j+1+1)).dir = (s (j+1)).dir.cw ∨
          (s (j+1)).dir.cw = .W := by
        rcases nx' with ⟨a, b⟩ | ⟨a, b⟩
        · left; rw [a, b, p1, p2, hpos]; exact ⟨rfl, rfl⟩
        · right; rw [← a, p2]
      cases hd : (s (j+1)).dir <;> simp only [read, hpos, hd, edge, Prod.mk.injEq, reduceCtorEq,
        and_false, and_true] at hr
      · rw [hd] at aft
        rcases aft with ⟨a, b⟩ | a
        · simp only [read, a, b, Dir.cw, edge, height] at after
          simp [height] at eh; simp at after; omega
        · simp [Dir.cw] at a
      · rcases nx with ⟨a, b⟩ | ⟨_, b⟩
        · rw [← a, ← b, hpos, hd] at before
          simp [Dir.ccw, edge, height] at eh before; omega
        · rw [hd] at b; simp at b
    · have no : w ((s (j+1)).phase (read (s (j+1)))) = .L := by
        rw [hr]; revert no; cases w ((s (j+1)).phase (x, y, true)) <;> simp
      obtain ⟨p1, p2⟩ := step_L no
      cases hd : (s (j+1)).dir <;> simp only [read, hpos, hd, edge, Prod.mk.injEq, reduceCtorEq,
        and_false, and_true] at hr
      · rcases nx with ⟨a, b⟩ | ⟨_, b⟩
        · rw [← a, ← b, hpos, hd] at before
          simp [Dir.ccw, edge, height] at eh before; omega
        · rw [hd] at b; simp at b
      · rw [hd] at p1 p2; rw [hpos] at p1
        rcases nx' with ⟨a, b⟩ | ⟨a, _⟩
        · simp only [read, a, b, p1, p2, Dir.ccw, go, edge, height] at after
          simp [height] at eh; simp at after; omega
        · rw [p2] at a; simp [Dir.ccw] at a
  have We : W e := by obtain ⟨k, _, hk⟩ := often 0; rw [← hk]; exact inW k
  -- The next read of `e` at or after time `k` finds the phase it has at time `k`.
  have later : ∀ k, ∃ k' ≥ k, read (s k') = e ∧ (s k').phase e = (s k).phase e := by
    intro k
    have ex : ∃ d, read (s (k+d)) = e := by
      obtain ⟨k', h1, h2⟩ := often k; exact ⟨k'-k, by rwa [Nat.add_sub_cancel' h1]⟩
    classical
    have same : ∀ d ≤ Nat.find ex, (s (k+d)).phase e = (s k).phase e := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have : read (s (k+d)) ≠ e := Nat.find_min ex (by omega)
        rw [← add_assoc, keep _ _ We, step_phase_ne _ (Ne.symm this), ih (by omega)]
    exact ⟨_, by omega, Nat.find_spec ex, same _ le_rfl⟩
  have all : ∀ p, ∃ k ≥ N + 1, read (s k) = e ∧ (s k).phase e = p := by
    obtain ⟨k0, h0, r0⟩ := often (N+1)
    refine reach_all (P := fun p => ∃ k ≥ N + 1, read (s k) = e ∧ (s k).phase e = p) ?_ _
      ⟨k0, h0, r0, rfl⟩
    rintro q ⟨k, hk, r, rfl⟩
    obtain ⟨k', h1, h2, h3⟩ := later (k+1)
    refine ⟨k', by omega, h2, ?_⟩
    rw [h3, keep _ _ We]; conv_lhs => rw [← r, step_phase_read, r]
  obtain ⟨p, hp, _⟩ := exists_L g 0
  obtain ⟨q, hq⟩ := exists_R g
  obtain ⟨k, h1, h2, h3⟩ := all p
  obtain ⟨k', h1', h2', h3'⟩ := all q
  have a := hl k h1 h2
  have b := hl k' h1' h2'
  rw [h3, hp] at a; rw [h3', hq] at b; rw [← b] at a; simp at a

/-- `s'` is the first state at or after `s` that reads outside `W`. -/
def Trip (w : ZMod n → Letter) (W : Edge → Prop) (s s' : State n) : Prop :=
  ∃ N, (∀ k < N, W (read ((step w)^[k] s))) ∧ ¬ W (read s') ∧ s' = (step w)^[N] s

variable {W : Edge → Prop}

theorem exists_trip (g : Good w) (fin : {e | W e}.Finite) (s : State n) : ∃ s', Trip w W s s' := by
  have ex : ∃ N, ¬ W (read ((step w)^[N] s)) := by
    by_contra no
    push Not at no
    refine no_endless g W fin (fun k => (step w)^[k] s) no ?_ ?_
    · intro k e _; simp only [Function.iterate_succ_apply']
    · intro k; left; simp [Function.iterate_succ_apply']
  classical
  exact ⟨_, Nat.find ex, fun k hk => not_not.mp (Nat.find_min ex hk), Nat.find_spec ex, rfl⟩

theorem trip_unique {s a b : State n} (h1 : Trip w W s a) (h2 : Trip w W s b) : a = b := by
  obtain ⟨N, i, o, rfl⟩ := h1
  obtain ⟨M, i', o', rfl⟩ := h2
  rcases lt_trichotomy N M with h | h | h
  · exact absurd (i' N h) o
  · rw [h]
  · exact absurd (i M h) o'

theorem trip_out {s : State n} (h : ¬ W (read s)) : Trip w W s s := ⟨0, by simp, h, rfl⟩

theorem trip_step {s s' : State n} (h : W (read s)) : Trip w W s s' ↔ Trip w W (step w s) s' := by
  constructor
  · rintro ⟨N, i, o, rfl⟩
    rcases N with _ | N
    · exact absurd h o
    · exact ⟨N, fun k hk => i (k+1) (by omega), o, rfl⟩
  · rintro ⟨N, i, o, rfl⟩
    refine ⟨N+1, ?_, o, rfl⟩
    rintro (_ | k) hk
    · exact h
    · exact i k (by omega)

/-- Same pose and same phases in the window: the runs inside it are the same. -/
theorem run_agree {s r : State n} (p : r.pos = s.pos) (d : r.dir = s.dir)
    (a : ∀ e, W e → r.phase e = s.phase e) (N : ℕ) (i : ∀ k < N, W (read ((step w)^[k] s))) :
    ((step w)^[N] r).pos = ((step w)^[N] s).pos ∧ ((step w)^[N] r).dir = ((step w)^[N] s).dir ∧
    (∀ e, W e → ((step w)^[N] r).phase e = ((step w)^[N] s).phase e) ∧
    (∀ e, ¬ W e → ((step w)^[N] r).phase e = r.phase e) := by
  induction N with
  | zero => exact ⟨p, d, a, fun _ _ => rfl⟩
  | succ N ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun k hk => i k (by omega))
    have hN := i N (by omega)
    simp only [Function.iterate_succ_apply']
    generalize (step w)^[N] r = r' at *
    generalize (step w)^[N] s = s' at *
    have e : read r' = read s' := by unfold read; rw [h1, h2]
    have ph : r'.phase (read r') = s'.phase (read s') := by rw [e]; exact h3 _ hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases l : w (s'.phase (read s')) with _ | _
      · rw [(step_R l).1, (step_R (ph ▸ l)).1, h1]
      · rw [(step_L l).1, (step_L (ph ▸ l)).1, h1, h2]
    · rcases l : w (s'.phase (read s')) with _ | _
      · rw [(step_R l).2, (step_R (ph ▸ l)).2, h2]
      · rw [(step_L l).2, (step_L (ph ▸ l)).2, h2]
    · intro f hf
      by_cases h : f = read s'
      · rw [h, step_phase_read]; conv_lhs => rw [← e, step_phase_read, ph]
      · rw [step_phase_ne _ h, step_phase_ne _ (by rwa [e]), h3 f hf]
    · intro f hf
      have : f ≠ read r' := fun h => hf (by rw [h, e]; exact hN)
      rw [step_phase_ne _ this, h4 f hf]

theorem trip_agree {s s' r : State n} (T : Trip w W s s') (p : r.pos = s.pos) (d : r.dir = s.dir)
    (a : ∀ e, W e → r.phase e = s.phase e) : ∃ r', Trip w W r r' ∧ r'.pos = s'.pos ∧
      r'.dir = s'.dir ∧ (∀ e, W e → r'.phase e = s'.phase e) ∧
      (∀ e, ¬ W e → r'.phase e = r.phase e) := by
  obtain ⟨N, i, o, rfl⟩ := T
  obtain ⟨h1, h2, h3, h4⟩ := run_agree p d a N i
  refine ⟨_, ⟨N, ?_, ?_, rfl⟩, h1, h2, h3, h4⟩
  · intro k hk
    obtain ⟨h1, h2, _⟩ := run_agree p d a k (fun j hj => i j (by omega))
    unfold read at *; rw [h1, h2]; exact i k hk
  · unfold read at *; rw [h1, h2]; exact o

end I55
