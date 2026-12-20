module

public import I55Model
@[expose] public section

/-! # Phases: the clocks `rho` and `lam`, and marks -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace I55

variable {n : ℕ} [NeZero n] (w : ZMod n → Letter)

theorem count_succ (c : Letter) (k : ℕ) :
    count w c (k+1) = count w c k + if w (k : ZMod n) = c then 1 else 0 := by
  unfold count; rw [Nat.count_succ]

theorem count_mono (c : Letter) {a b : ℕ} (h : a ≤ b) : count w c a ≤ count w c b :=
  Nat.count_monotone _ h

/-- Every value below the count is taken just before some letter `c`. -/
theorem exists_count (c : Letter) (k a : ℕ) (h : a < count w c k) :
    ∃ j < k, w (j : ZMod n) = c ∧ count w c j = a := by
  induction k with
  | zero => simp [count] at h
  | succ k ih =>
    rw [count_succ] at h
    by_cases h' : a < count w c k
    · obtain ⟨j, hj, r⟩ := ih h'; exact ⟨j, by omega, r⟩
    · split at h
      · exact ⟨k, by omega, by assumption, by omega⟩
      · omega

/-- The number of `c`'s before a phase, modulo their number in the word. -/
def clock (c : Letter) (q : ZMod n) : ZMod (count w c n) := (count w c q.val : ℕ)

theorem clock_succ (c : Letter) (q : ZMod n) :
    clock w c (q+1) = clock w c q + if w q = c then 1 else 0 := by
  have hq : ((q.val : ℕ) : ZMod n) = q := ZMod.natCast_zmod_val q
  have key : (count w c (q.val+1) : ZMod (count w c n)) = clock w c q + if w q = c then 1 else 0 := by
    rw [count_succ, hq]; unfold clock; split <;> simp
  rw [← key]
  unfold clock
  have lt := ZMod.val_lt q
  by_cases h : q.val + 1 < n
  · have : (q + 1).val = q.val + 1 := by
      conv_lhs => rw [← hq]
      rw [← Nat.cast_add_one, ZMod.val_natCast_of_lt h]
    rw [this]
  · have e : q.val + 1 = n := by omega
    have : q + 1 = 0 := by rw [← hq]; exact_mod_cast (by rw [e]; exact ZMod.natCast_self n)
    rw [this, e, ZMod.natCast_self, ZMod.val_zero]; exact Nat.cast_zero

theorem exists_phase (c : Letter) (hc : 0 < count w c n) (a : ZMod (count w c n)) :
    ∃ q, w q = c ∧ clock w c q = a := by
  have : NeZero (count w c n) := ⟨hc.ne'⟩
  obtain ⟨j, hj, h1, h2⟩ := exists_count w c n a.val (ZMod.val_lt a)
  refine ⟨(j : ZMod n), h1, ?_⟩
  unfold clock
  rw [ZMod.val_natCast_of_lt hj, h2, ZMod.natCast_zmod_val]

theorem count_lt (c : Letter) (q : ZMod n) (h : w q = c) : count w c q.val < count w c n := by
  have := count_succ w c q.val
  rw [ZMod.natCast_zmod_val, ite_eq_left h] at this
  have := count_mono w c (Nat.succ_le_of_lt (ZMod.val_lt q))
  simp only [Nat.succ_eq_add_one] at this; omega

theorem phase_unique (c : Letter) {p q : ZMod n} (hp : w p = c) (hq : w q = c)
    (h : clock w c p = clock w c q) : p = q := by
  have e : count w c p.val = count w c q.val := by
    unfold clock at h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt (count_lt w c p hp), Nat.mod_eq_of_lt (count_lt w c q hq)] at h
  have : p.val = q.val := by
    rcases lt_trichotomy p.val q.val with h' | h' | h'
    · have a := count_succ w c p.val
      rw [ZMod.natCast_zmod_val, ite_eq_left hp] at a
      have := count_mono w c (Nat.succ_le_of_lt h')
      simp only [Nat.succ_eq_add_one] at this; omega
    · exact h'
    · have a := count_succ w c q.val
      rw [ZMod.natCast_zmod_val, ite_eq_left hq] at a
      have := count_mono w c (Nat.succ_le_of_lt h')
      simp only [Nat.succ_eq_add_one] at this; omega
  exact ZMod.val_injective n this

/-- The mark bit of a phase. -/
def mk (q : ZMod n) : ZMod 2 := (count w .L q.val : ℕ)

theorem marked_iff (q : ZMod n) : Marked w q ↔ mk w q = 1 := by
  unfold Marked mk; exact (ZMod.natCast_eq_one_iff_odd).symm

variable {w}

theorem mk_eq (g : Good w) (q : ZMod n) :
    mk w q = ZMod.castHom (even_iff_two_dvd.mp g.L_even) (ZMod 2) (clock w .L q) := by
  unfold mk clock; simp

theorem mk_succ (g : Good w) (q : ZMod n) : mk w (q+1) = mk w q + if w q = .L then 1 else 0 := by
  rw [mk_eq g, mk_eq g, clock_succ, map_add]; congr 1; split
  · exact map_one _
  · exact map_zero _

/-- `L` phases with either mark bit exist. -/
theorem exists_L (g : Good w) (b : ZMod 2) : ∃ q, w q = .L ∧ mk w q = b := by
  obtain ⟨q, h1, h2⟩ := exists_phase w .L g.L_pos (b.val : ℕ)
  refine ⟨q, h1, ?_⟩
  rw [mk_eq g, h2]; simp

theorem exists_R (g : Good w) : ∃ q, w q = .R := by
  obtain ⟨q, h, _⟩ := exists_phase w .R g.R_pos 0; exact ⟨q, h⟩

/-- If a property of phases survives advancing while a letter shows, the other letter is reached. -/
theorem reach {P : ZMod n → Prop} (c : Letter) (hc : ∃ q, w q ≠ c)
    (adv : ∀ q, P q → w q = c → P (q+1)) (q : ZMod n) (h : P q) : ∃ q', P q' ∧ w q' ≠ c := by
  by_contra no
  push Not at no
  have all : ∀ k : ℕ, P (q + k) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih => have := adv _ ih (no _ ih); push_cast; rwa [← add_assoc]
  obtain ⟨q0, h0⟩ := hc
  apply h0; apply no
  have := all (q0 - q).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- If a property of phases survives advancing, it holds for every phase once it holds for one. -/
theorem reach_all {P : ZMod n → Prop} (adv : ∀ q, P q → P (q+1)) (q : ZMod n) (h : P q)
    (q0 : ZMod n) : P q0 := by
  have all : ∀ k : ℕ, P (q + k) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih => have := adv _ ih; push_cast; rwa [← add_assoc]
  have := all (q0 - q).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

theorem ne_R {q : ZMod n} : w q ≠ .R ↔ w q = .L := by cases w q <;> simp
theorem ne_L {q : ZMod n} : w q ≠ .L ↔ w q = .R := by cases w q <;> simp

end I55
