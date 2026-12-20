module

public import I55Layer
@[expose] public section

/-! # Choosing the layer, and the entries and exits of Step 4 -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace I55

variable {n : ℕ} [NeZero n] {w : ZMod n → Letter}

theorem two_way {α : Type*} (P P' : ℤ → α → α → Prop) (hP : ∀ k a, ∃ b, P k a b)
    (hP' : ∀ k b, ∃ a, P' k a b) (k0 : ℤ) (a0 : α) : ∃ q : ℤ → α, q k0 = a0 ∧
      (∀ k, k0 ≤ k → P k (q k) (q (k+1))) ∧ ∀ k, k < k0 → P' k (q k) (q (k+1)) := by
  choose f hf using hP
  choose f' hf' using hP'
  let u : ℕ → α := fun i => Nat.rec a0 (fun i a => f (k0+i) a) i
  let d : ℕ → α := fun i => Nat.rec a0 (fun i b => f' (k0-i-1) b) i
  refine ⟨fun k => if k0 ≤ k then u (k-k0).toNat else d (k0-k).toNat, by simp [u], ?_, ?_⟩
  · intro k hk
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = k0 + i := ⟨(k-k0).toNat, by omega⟩
    have e1 : (k0 + i - k0).toNat = i := by omega
    have e2 : (k0 + i + 1 - k0).toNat = i+1 := by omega
    simp only [hk, show k0 ≤ k0 + i + 1 by omega, ite_true, e1, e2]
    exact hf _ _
  · intro k hk
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = k0 - i - 1 := ⟨(k0-k-1).toNat, by omega⟩
    have e1 : (k0 - (k0 - i - 1)).toNat = i+1 := by omega
    have e3 : d i = if k0 ≤ k0 - i - 1 + 1 then u (k0 - i - 1 + 1 - k0).toNat
        else d (k0 - (k0 - i - 1 + 1)).toNat := by
      split
      · obtain rfl : i = 0 := by omega
        simp [u, d]
      · congr 1; omega
    simp only [show ¬ k0 ≤ k0 - i - 1 by omega, ite_false, e1, ← e3]
    exact hf' _ _

/-- Shifts of the residues that the inner phases and the charge allow. -/
def Adm (w : ZMod n → Letter) (t : ℤ) : AddSubgroup (Res w) where
  carrier := {v | (∀ i, ¬ (0 ≤ i ∧ i ≤ t) → v.1 i = 0) ∧ (∀ j, ¬ (1 ≤ j ∧ j ≤ t) → v.2 j = 0) ∧
    ∀ j, ∃ x, v.2 j = x + x}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun i h => by simp [a1 i h, b1 i h], fun i h => by simp [a2 i h, b2 i h], fun j => ?_⟩
    obtain ⟨x, hx⟩ := a3 j; obtain ⟨y, hy⟩ := b3 j
    exact ⟨x+y, by simp only [Prod.snd_add, Pi.add_apply, hx, hy]; ring⟩
  neg_mem' := by
    rintro a ⟨a1, a2, a3⟩
    refine ⟨fun i h => by simp [a1 i h], fun i h => by simp [a2 i h], fun j => ?_⟩
    obtain ⟨x, hx⟩ := a3 j
    exact ⟨-x, by simp only [Prod.snd_neg, Pi.neg_apply, hx]; ring⟩

theorem res_supp (t : ℤ) (s : State n) : (∀ i, ¬ (0 ≤ i ∧ i ≤ t) → (res w t s).1 i = 0) ∧
    (∀ j, ¬ (1 ≤ j ∧ j ≤ t) → (res w t s).2 j = 0) :=
  ⟨fun i h => by simp [res, h], fun j h => by simp only [res, h, ite_false]⟩

theorem res_of_gate {t : ℤ} {s : State n} {r : Res w} (h1 : ∀ i, ¬ (0 ≤ i ∧ i ≤ t) → r.1 i = 0)
    (h2 : ∀ j, ¬ (1 ≤ j ∧ j ≤ t) → r.2 j = 0)
    (h : ∀ k, 0 ≤ k → k < 2*t+1 → Gate r k (sh t s k) (sh t s (k+1))) : res w t s = r := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · by_cases hi : 0 ≤ i ∧ i ≤ t
    · have := h (2*i) (by omega) (by omega)
      simp only [Gate] at this
      rw [ite_eq_left (by omega), show 2*i/2 = i by omega] at this
      simp only [res, hi, and_self, ite_true, this]
    · rw [h1 i hi, (res_supp t s).1 i hi]
  · by_cases hj : 1 ≤ j ∧ j ≤ t
    · have := h (2*j-1) (by omega) (by omega)
      simp only [Gate] at this
      rw [ite_eq_right (by omega), show (2*j-1+1)/2 = j by omega, show 2*j-1+1 = 2*j by ring] at this
      simp only [res, hj, and_self, ite_true, this]
    · rw [h2 j hj, (res_supp t s).2 j hj]

section lift
variable {c : ℤ → ℤ → ZMod 2} {F : State n → Prop} {t m : ℤ}

/-- Any phases can be written on the layer, as long as the two mark bits at each closed vertex keep
their sum. The unit squares just outside the layer absorb the change. -/
theorem realize (g : Good w) {s : State n} (h : Bal w c s) (q : ℤ → ZMod n)
    (hq : ∀ i, 0 ≤ i → i < t → mk w (q (2*i+1)) + mk w (q (2*i+2)) =
      mk w (sh t s (2*i+1)) + mk w (sh t s (2*i+2))) :
    ∃ s', Bal w c s' ∧ s'.pos = s.pos ∧ s'.dir = s.dir ∧
      (∀ e, Tri (t+1) m e → s'.phase e = s.phase e) ∧
      ∀ k, 0 ≤ k → k ≤ 2*t+1 → sh t s' k = q k := by
  classical
  choose L hL using fun β => exists_L g β
  let δ : ℤ → ZMod 2 := fun k => mk w (q k) + mk w (sh t s k)
  let φ : ℤ → ℤ → ZMod 2 := fun a b =>
    if a + b = t - 1 ∧ -1 ≤ a ∧ a ≤ t then (if a = t then δ (2*t+1) else δ (2*a+2)) else 0
  let D : Edge → ZMod 2 := fun e => φ e.1 e.2.1 + if e.2.2 then φ (e.1-1) e.2.1 else φ e.1 (e.2.1-1)
  let ph : Edge → ZMod n := fun e =>
    if 0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ e.1 + e.2.1 = t then q (2*e.1 + if e.2.2 then 0 else 1)
    else if D e = 0 then s.phase e else L (mk w (s.phase e) + D e)
  have bits : ∀ e, mk w (ph e) = mk w (s.phase e) + D e := by
    rintro ⟨x, y, b⟩
    by_cases h1 : 0 ≤ x ∧ 0 ≤ y ∧ x + y = t
    · obtain rfl : y = t - x := by omega
      have a0 : φ x (t-x) = 0 := by simp only [φ]; rw [ite_eq_right (by omega)]
      simp only [ph, h1, and_self, ite_true, D, a0, zero_add]
      cases b
      · have e1 : s.phase (x, t-x, false) = sh t s (2*x+1) := by unfold sh; rw [sE_odd]
        simp only [Bool.false_eq_true, ite_false, e1]
        by_cases h2 : x = t
        · have : φ x (t-x-1) = δ (2*t+1) := by
            simp only [φ]; rw [ite_eq_left (by omega), ite_eq_left h2]
          rw [this, h2]; simp only [δ]; linear_combination (-mk w (sh t s (2*t+1))) * two0
        · have : φ x (t-x-1) = δ (2*x+2) := by
            simp only [φ]; rw [ite_eq_left (by omega), ite_eq_right h2]
          rw [this]; simp only [δ]
          linear_combination hq x (by omega) (by omega) -
            (mk w (q (2*x+2))) * two0
      · have e1 : s.phase (x, t-x, true) = sh t s (2*x) := by unfold sh; rw [sE_even]
        have : φ (x-1) (t-x) = δ (2*x) := by
          simp only [φ]; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; ring
        simp only [ite_true, e1, this, add_zero, δ]
        linear_combination (-mk w (sh t s (2*x))) * two0
    · by_cases h2 : D (x, y, b) = 0
      · simp only [ph, h1, h2, ite_true, ite_false, add_zero]
      · simp only [ph, h1, h2, ite_false, (hL _).2]
  refine ⟨⟨ph, s.pos, s.dir⟩, h.flip rfl φ ?_ ?_, rfl, rfl, ?_, ?_⟩
  · intro x y; rw [bits]; simp [D, add_assoc]
  · intro x y; rw [bits]; simp [D, add_assoc]
  · rintro ⟨x, y, b⟩ he
    simp only [Tri] at he
    have d0 : D (x, y, b) = 0 := by
      cases b <;> simp only [D, φ, ite_true, ite_false, Bool.false_eq_true] <;>
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> simp
    simp only [ph, d0, ite_true]; rw [ite_eq_right (by omega)]
  · intro k h0 h1
    rcases even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [sh, sE_even, ph]; rw [ite_eq_left (by omega)]; simp
    · simp only [sh, sE_odd, ph]; rw [ite_eq_left (by omega)]; simp

/-- The residues and one phase can be prescribed. Above that place every phase then shows the
letter of the gate below it, and below that place the letter of the gate above it. -/
theorem arrange (g : Good w) (I : Inv w c (Tri t m) F) (tm : t < m) {s : State n} (h : Bal w c s)
    (b : Bd t m s.pos s.dir) (v : Res w) (hv : v ∈ Adm w t) (P : Vertex) (d : Dir)
    (b' : Bd t m P d) (k0 : ℤ) (a0 : ZMod n) (hk : 0 ≤ k0 ∧ k0 ≤ 2*t+1) :
    ∃ s', Bal w c s' ∧ s'.pos = P ∧ s'.dir = d ∧ (∀ e, Tri (t+1) m e → s'.phase e = s.phase e) ∧
      res w t s' = res w t s + v ∧ sh t s' k0 = a0 ∧
      (∀ k, k0 < k → k ≤ 2*t+1 → w (sh t s' k) = gl (k-1)) ∧
      (∀ k, 0 ≤ k → k < k0 → w (sh t s' k) = gl k) := by
  obtain ⟨v1, v2, v3⟩ := hv
  obtain ⟨r, rc, rp, rd, rs⟩ := to_pose g I tm h b P d b'
  set ρ : Res w := res w t s + v with hρ
  obtain ⟨q, q0, qu, qd⟩ := two_way (fun k a b => Gate ρ k a b ∧ w b = gl k)
    (fun k a b => Gate ρ k a b ∧ w a = gl k)
    (by intro k a
        unfold Gate gl
        split
        · obtain ⟨b, h1, h2⟩ := exists_phase w .R g.R_pos (clock w .R a + ρ.1 (k/2))
          exact ⟨b, by rw [h2]; ring, h1⟩
        · obtain ⟨b, h1, h2⟩ := exists_phase w .L g.L_pos (clock w .L a + ρ.2 ((k+1)/2))
          exact ⟨b, by rw [h2]; ring, h1⟩)
    (by intro k b
        unfold Gate gl
        split
        · obtain ⟨a, h1, h2⟩ := exists_phase w .R g.R_pos (clock w .R b - ρ.1 (k/2))
          exact ⟨a, by rw [h2]; ring, h1⟩
        · obtain ⟨a, h1, h2⟩ := exists_phase w .L g.L_pos (clock w .L b - ρ.2 ((k+1)/2))
          exact ⟨a, by rw [h2]; ring, h1⟩) k0 a0
  have gates : ∀ k, Gate ρ k (q k) (q (k+1)) := fun k => by
    rcases le_or_gt k0 k with h | h
    · exact (qu k h).1
    · exact (qd k h).1
  obtain ⟨s', b1, b2, b3, b4, b5⟩ := realize (t := t) (m := m) g rc.bal q (by
    intro i i0 i1
    have A := gates (2*i+1)
    have B := gate_res (w := w) (t := t) r (k := 2*i+1) (by omega) (by omega)
    rw [rc.res] at B
    simp only [Gate] at A B
    rw [ite_eq_right (by omega), show (2*i+1+1)/2 = i+1 by omega, show 2*i+1+1 = 2*i+2 by ring] at A B
    obtain ⟨x, hx⟩ := v3 (i+1)
    have A' : clock w .L (q (2*i+2)) - clock w .L (q (2*i+1)) =
        clock w .L (sh t r (2*i+2)) - clock w .L (sh t r (2*i+1)) + (x + x) := by
      rw [A, B, hρ, ← hx]; rfl
    have := congrArg (ZMod.castHom (even_iff_two_dvd.mp g.L_even) (ZMod 2)) A'
    simp only [map_sub, map_add, ← mk_eq g] at this
    linear_combination this + (mk w (q (2*i+1)) - mk w (sh t r (2*i+1)) +
      ZMod.castHom (even_iff_two_dvd.mp g.L_even) (ZMod 2) x) * two0)
  refine ⟨s', b1, b2.trans rp, b3.trans rd, fun e he => (b4 e he).trans (rc.inner e he), ?_,
    (b5 k0 hk.1 hk.2).trans q0, ?_, ?_⟩
  · refine res_of_gate (fun i hi => ?_) (fun j hj => ?_) (fun k h0 h1 => ?_)
    · simp [hρ, v1 i hi, (res_supp t s).1 i hi]
    · simp [hρ, v2 j hj, (res_supp t s).2 j hj]
    · rw [b5 k h0 h1.le, b5 (k+1) (by omega) (by omega)]; exact gates k
  · intro k h1 h2
    rw [b5 k (by omega) h2]
    have := (qu (k-1) (by omega)).2; rwa [sub_add_cancel] at this
  · intro k h1 h2; rw [b5 k h1 (by omega)]; exact (qd k h2).2

/-! ## Entries, trips and exits -/

/-- `σ` can be carried to a state with the inner phases of `T'`, changing the residues by `x`. -/
def Carry (w : ZMod n → Letter) (c : ℤ → ℤ → ZMod 2) (t m : ℤ) (F : State n → Prop)
    (σ T' : State n) (x : Res w) : Prop :=
  ∃ σ', Bal w c σ' ∧ Bd t m σ'.pos σ'.dir ∧ (∀ e, Tri (t+1) m e → σ'.phase e = T'.phase e) ∧
    F σ' = F σ ∧ res w t σ' = res w t σ + x

/-- The change in the residues when leaving past `y_j` in pattern A. -/
def B (w : ZMod n → Letter) (t j : ℤ) : Res w := G w t (2*j-2) + G w t (2*j-1)
/-- The change in the residues when entering at port `i` from the right. -/
def A (w : ZMod n → Letter) (t i : ℤ) : Res w := G w t (2*i-1) + G w t (2*i)

theorem G_low (t : ℤ) : G w t (-1) = 0 := by
  simp only [G]; rw [ite_eq_right (by omega)]
  refine Prod.ext rfl (funext fun j => ?_); simp; omega
theorem G_high (t : ℤ) : G w t (2*t+1) = 0 := by
  simp only [G]; rw [ite_eq_right (by omega)]
  refine Prod.ext rfl (funext fun j => ?_); simp; omega

/-- Leaving past `y_j` when the two places there show `R` and `L`. -/
theorem exitA (g : Good w) (I : Inv w c (Tri t m) F) {s : State n} (h : Bal w c s) {j : ℤ}
    (j0 : 1 ≤ j) (j1 : j ≤ t+1) (hp : s.pos = (j, t+1-j)) (hd : s.dir = .W)
    (l1 : w (sh t s (2*j-1)) = .R) (l2 : j ≤ t → w (sh t s (2*j)) = .L) :
    Carry w c t m F s s (B w t j) := by
  have e1 : read s = sE t (2*j-1) := by
    rw [read_eq hp hd, show 2*j-1 = 2*(j-1)+1 by ring, sE_odd]; simp [edge]; ring
  obtain ⟨q1, s1, d1⟩ := shell_step g I h (k := 2*j-1) (by omega) e1
  obtain ⟨p1, p1'⟩ := walk_R hp hd e1 l1
  have g1 : dr w t (2*j-1) .R = G w t (2*j-2) := by
    rw [dr, show gl (2*j-1) = .L by rw [show 2*j-1 = 2*(j-1)+1 by ring, gl_odd]]
    simp only [reduceCtorEq, ite_false]; congr 1; ring
  by_cases hj : j ≤ t
  · have e2 : read (step w s) = sE t (2*j) := by
      rw [read_eq p1 p1', sE_even]; simp [edge, Dir.cw]; omega
    have l2' : w (sh t (step w s) (2*j)) = .L := by
      rw [s1, ite_eq_right (by omega), add_zero]; exact l2 hj
    obtain ⟨q2, s2, d2⟩ := shell_step g I q1.bal (k := 2*j) (by omega) e2
    obtain ⟨p2, p2'⟩ := walk_L p1 p1' e2 l2'
    refine ⟨_, (q1.trans q2).bal, ?_, (q1.trans q2).inner, (q1.trans q2).F, ?_⟩
    · rw [p2, p2']; simp only [Bd, Tri, edge, go, Dir.ccw, Dir.cw]; omega
    · rw [d2, d1, l1, l2', g1, B, add_assoc]; simp [dr, gl_even]
  · obtain rfl : j = t+1 := by omega
    refine ⟨_, q1.bal, ?_, q1.inner, q1.F, ?_⟩
    · rw [p1, p1']; simp only [Bd, Tri, edge, Dir.cw]; omega
    · rw [d1, l1, g1, B, show 2*(t+1)-1 = 2*t+1 by ring, G_high, add_zero]

/-- Leaving past `y_j` when the two places there show `L` and `R`. -/
theorem exitB (g : Good w) (I : Inv w c (Tri t m) F) {s : State n} (h : Bal w c s) {j : ℤ}
    (j0 : 1 ≤ j) (j1 : j ≤ t+1) (hp : s.pos = (j, t+1-j)) (hd : s.dir = .W)
    (l1 : w (sh t s (2*j-1)) = .L) (l2 : w (sh t s (2*j-2)) = .R) :
    Carry w c t m F s s (- B w t j) := by
  have e1 : read s = sE t (2*j-1) := by
    rw [read_eq hp hd, show 2*j-1 = 2*(j-1)+1 by ring, sE_odd]; simp [edge]; ring
  obtain ⟨q1, s1, d1⟩ := shell_step g I h (k := 2*j-1) (by omega) e1
  obtain ⟨p1, p1'⟩ := walk_L hp hd e1 l1
  have g1 : dr w t (2*j-1) .L = - G w t (2*j-1) := by
    rw [dr, show gl (2*j-1) = .L by rw [show 2*j-1 = 2*(j-1)+1 by ring, gl_odd]]; simp
  have g2 : dr w t (2*j-2) .R = - G w t (2*j-2) := by
    rw [dr, show gl (2*j-2) = .R by rw [show 2*j-2 = 2*(j-1) by ring, gl_even]]; simp
  have e2 : read (step w s) = sE t (2*j-2) := by
    rw [read_eq p1 p1', show 2*j-2 = 2*(j-1) by ring, sE_even]; simp [edge, go, Dir.ccw]; omega
  have l2' : w (sh t (step w s) (2*j-2)) = .R := by
    rw [s1, ite_eq_right (by omega), add_zero]; exact l2
  obtain ⟨q2, s2, d2⟩ := shell_step g I q1.bal (k := 2*j-2) (by omega) e2
  obtain ⟨p2, p2'⟩ := walk_R p1 p1' e2 l2'
  refine ⟨_, (q1.trans q2).bal, ?_, (q1.trans q2).inner, (q1.trans q2).F, ?_⟩
  · rw [p2, p2']; simp only [Bd, Tri, edge, go, Dir.ccw, Dir.cw]; omega
  · rw [d2, d1, l1, l2', g1, g2, B]; abel

/-- Entering at port `i` from the left. -/
theorem enterL (g : Good w) (I : Inv w c (Tri t m) F) {s : State n} (h : Bal w c s) {i : ℤ}
    (i0 : 0 ≤ i) (i1 : i ≤ t)
    (hp : s.pos = if i = 0 then (0, t+1) else (i-1, t-(i-1)))
    (hd : s.dir = if i = 0 then .N else .E)
    (l1 : 0 < i → w (sh t s (2*i-1)) = .L) (l2 : w (sh t s (2*i)) = .R) :
    ∃ s', Q w c t m F s s' ∧ s'.pos = (i, t+1-i) ∧ s'.dir = .E ∧
      res w t s' = res w t s - A w t i ∧ ∀ k, k ≠ 2*i-1 → k ≠ 2*i → sh t s' k = sh t s k := by
  have g2 : dr w t (2*i) .R = - G w t (2*i) := by rw [dr, gl_even]; simp
  by_cases hi : i = 0
  · subst hi
    simp only [ite_true] at hp hd
    have e1 : read s = sE t (2*0) := by rw [read_eq hp hd, sE_even]; simp [edge]
    obtain ⟨q1, s1, d1⟩ := shell_step g I h (k := 2*0) (by omega) e1
    obtain ⟨p1, p1'⟩ := walk_R hp hd e1 l2
    refine ⟨_, q1, by rw [p1]; simp, p1', ?_, fun k _ hk => by rw [s1, ite_eq_right hk, add_zero]⟩
    rw [d1, l2, g2, A, show (2*0-1 : ℤ) = -1 by ring, G_low]; abel
  · simp only [hi, ite_false] at hp hd
    have e1 : read s = sE t (2*i-1) := by
      rw [read_eq hp hd, show 2*i-1 = 2*(i-1)+1 by ring, sE_odd]; simp [edge]
    obtain ⟨q1, s1, d1⟩ := shell_step g I h (k := 2*i-1) (by omega) e1
    obtain ⟨p1, p1'⟩ := walk_L hp hd e1 (l1 (by omega))
    have g1 : dr w t (2*i-1) .L = - G w t (2*i-1) := by
      rw [dr, show gl (2*i-1) = .L by rw [show 2*i-1 = 2*(i-1)+1 by ring, gl_odd]]; simp
    have e2 : read (step w s) = sE t (2*i) := by
      rw [read_eq p1 p1', sE_even]; simp [edge, go, Dir.ccw]; omega
    have l2' : w (sh t (step w s) (2*i)) = .R := by
      rw [s1, ite_eq_right (by omega), add_zero]; exact l2
    obtain ⟨q2, s2, d2⟩ := shell_step g I q1.bal (k := 2*i) (by omega) e2
    obtain ⟨p2, p2'⟩ := walk_R p1 p1' e2 l2'
    refine ⟨_, q1.trans q2, ?_, p2', ?_, fun k h1 h2 => ?_⟩
    · rw [p2]; simp [go]; ring
    · rw [d2, d1, l2', l1 (by omega), g1, g2, A]; abel
    · rw [s2, s1, ite_eq_right h1, ite_eq_right h2]; simp

/-- Entering at port `i` from the right. -/
theorem enterR (g : Good w) (I : Inv w c (Tri t m) F) {s : State n} (h : Bal w c s) {i : ℤ}
    (i0 : 0 ≤ i) (i1 : i ≤ t) (hp : s.pos = (i, t-i)) (hd : s.dir = .E)
    (l1 : w (sh t s (2*i+1)) = .R) (l2 : w (sh t s (2*i)) = .L) :
    ∃ s', Q w c t m F s s' ∧ s'.pos = (i, t+1-i) ∧ s'.dir = .E ∧
      res w t s' = res w t s + A w t i ∧
      ∀ k, sh t s' k = sh t s k + if k = 2*i ∨ k = 2*i+1 then 1 else 0 := by
  have e1 : read s = sE t (2*i+1) := by rw [read_eq hp hd, sE_odd]; rfl
  obtain ⟨q1, s1, d1⟩ := shell_step g I h (k := 2*i+1) (by omega) e1
  obtain ⟨p1, p1'⟩ := walk_R hp hd e1 l1
  have e2 : read (step w s) = sE t (2*i) := by rw [read_eq p1 p1', sE_even]; rfl
  have l2' : w (sh t (step w s) (2*i)) = .L := by
    rw [s1, ite_eq_right (by omega), add_zero]; exact l2
  obtain ⟨q2, s2, d2⟩ := shell_step g I q1.bal (k := 2*i) (by omega) e2
  obtain ⟨p2, p2'⟩ := walk_L p1 p1' e2 l2'
  refine ⟨_, q1.trans q2, ?_, p2', ?_, fun k => ?_⟩
  · rw [p2]; simp [go, Dir.cw]; ring
  · rw [d2, d1, l2', l1, A]; simp [dr, gl_even, gl_odd]; abel
  · rw [s2, s1]
    by_cases a : k = 2*i
    · simp [a]
    · by_cases b : k = 2*i+1 <;> simp [a, b]

theorem iterate_keep (g : Good w) {W : Edge → Prop} (I : Inv w c W F) {s : State n}
    (h : Bal w c s) (N : ℕ) : Bal w c ((step w)^[N] s) ∧ F ((step w)^[N] s) = F s := by
  induction N with
  | zero => exact ⟨h, rfl⟩
  | succ N ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.step g, (I.step _ ih.1).trans ih.2⟩

theorem trip_keep (g : Good w) {W W' : Edge → Prop} (I : Inv w c W F) {s s' : State n}
    (h : Bal w c s) (T : Trip w W' s s') : Bal w c s' ∧ F s' = F s := by
  obtain ⟨N, _, _, rfl⟩ := T; exact iterate_keep g I h N

/-- A trip through the inner window depends only on the inner phases and leaves the layer alone. -/
theorem ride (g : Good w) (I : Inv w c (Tri t m) F) {T T' s : State n}
    (tr : Trip w (Tri (t+1) m) T T') (h : Bal w c s) (p : s.pos = T.pos) (d : s.dir = T.dir)
    (a : ∀ e, Tri (t+1) m e → s.phase e = T.phase e) : ∃ s', Bal w c s' ∧ F s' = F s ∧
      s'.pos = T'.pos ∧ s'.dir = T'.dir ∧ (∀ e, Tri (t+1) m e → s'.phase e = T'.phase e) ∧
      (∀ k, sh t s' k = sh t s k) ∧ res w t s' = res w t s := by
  obtain ⟨s', tr', h1, h2, h3, h4⟩ := trip_agree tr p d a
  have k1 := trip_keep g I h tr'
  have k2 : ∀ k, sh t s' k = sh t s k := fun k => h4 _ inner_sE
  exact ⟨s', k1.1, k1.2, h1, h2, h3, k2, res_congr fun k _ _ => k2 k⟩

theorem Carry.free {σ T' s : State n} {x : Res w} (h : Bal w c s)
    (f : ¬ Tri t m (edge s.pos s.dir)) (a : ∀ e, Tri (t+1) m e → s.phase e = T'.phase e)
    (hF : F s = F σ) (r : res w t s = res w t σ + x) : Carry w c t m F σ T' x :=
  ⟨s, h, Or.inl f, a, hF, r⟩

theorem Carry.after {σ T' s : State n} {x y : Res w} (k : Carry w c t m F s s y)
    (a : ∀ e, Tri (t+1) m e → s.phase e = T'.phase e)
    (hF : F s = F σ) (r : res w t s = res w t σ + x) : Carry w c t m F σ T' (x + y) := by
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := k
  exact ⟨s', h1, h2, fun e he => (h3 e he).trans (a e he), h4.trans hF, by rw [h5, r, add_assoc]⟩

/-- A trip ends at an edge free for the window, or at some `y_j` about to read its west edge. -/
theorem exit_pose {T T' : State n} (inn : Tri (t+1) m (read T))
    (tr : Trip w (Tri (t+1) m) T T') : ¬ Tri t m (read T') ∨
      ∃ j, 1 ≤ j ∧ j ≤ t+1 ∧ T'.pos = (j, t+1-j) ∧ T'.dir = .W := by
  obtain ⟨N, i, o, rfl⟩ := tr
  rcases N with _ | N
  · exact absurd inn o
  have a := i N (by omega)
  rw [Function.iterate_succ_apply'] at o ⊢
  rw [read_before (w := w)] at a
  generalize step w ((step w)^[N] T) = s at *
  unfold read at o ⊢
  by_cases f : Tri t m (edge s.pos s.dir)
  · right
    obtain ⟨_, ⟨x, y⟩, d⟩ := s
    cases d <;> simp only [Tri, edge, Dir.ccw] at a o f ⊢
    · omega
    · omega
    · omega
    · exact ⟨x, by omega, by omega, by simp; omega, trivial⟩
  · exact Or.inl f

/-- An entry into the inner window is next to an edge free for the window, or is a port. -/
theorem entry_pose {v : Vertex} {d : Dir} (a : Tri (t+1) m (edge v d))
    (b : ¬ Tri (t+1) m (edge v d.ccw)) : Bd t m v d ∨
      ∃ i, 0 ≤ i ∧ i ≤ t ∧ v = (i, t+1-i) ∧ d = .E := by
  by_cases f : Tri t m (edge v d.ccw)
  · right
    obtain ⟨x, y⟩ := v
    cases d <;> simp only [Tri, edge, Dir.ccw] at a b f ⊢
    · omega
    · exact ⟨x, by omega, by omega, by simp; omega, trivial⟩
    · omega
    · omega
  · exact Or.inl (Or.inr f)

section port
variable {σ T T' : State n} {i : ℤ}

theorem odd_gl (j : ℤ) : gl (2*j-1) = .L := by rw [show 2*j-1 = 2*(j-1)+1 by ring, gl_odd]
theorem even_gl (j : ℤ) : gl (2*j-2) = .R := by rw [show 2*j-2 = 2*(j-1) by ring, gl_even]

/-- The left entry at port `i`, followed by the trip. -/
theorem left_entry (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m)
    (i0 : 0 ≤ i) (i1 : i ≤ t) (hp : T.pos = (i, t+1-i)) (hd : T.dir = .E)
    (tr : Trip w (Tri (t+1) m) T T') (h : Bal w c σ) (b : Bd t m σ.pos σ.dir)
    (a : ∀ e, Tri (t+1) m e → σ.phase e = T.phase e) :
    (¬ Tri t m (read T') → Carry w c t m F σ T' (- A w t i)) ∧
    ∀ j, 1 ≤ j → j ≤ t+1 → T'.pos = (j, t+1-j) → T'.dir = .W →
      (i + 1 ≤ j → Carry w c t m F σ T' (- A w t i + B w t j)) ∧
      (j + 1 ≤ i → Carry w c t m F σ T' (- A w t i + - B w t j)) := by
  obtain ⟨p, hR⟩ := exists_R g
  obtain ⟨s, s1, s2, s3, s4, s5, s6, s7, s8⟩ := arrange g I tm h b 0 (Adm w t).zero_mem
    (if i = 0 then (0, t+1) else (i-1, t-(i-1))) (if i = 0 then .N else .E)
    (by split
        · simp [Bd, Tri, edge, Dir.ccw]
        · exact bd_u _) (2*i) p (by omega)
  rw [add_zero] at s5
  have Fs : F s = F σ := only_res g I t0 tm h s1 b (by
    rw [s2, s3]; split
    · simp [Bd, Tri, edge, Dir.ccw]
    · exact bd_u _) s4 s5
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := enterL g I s1 i0 i1 s2 s3
    (fun h => by rw [s8 _ (by omega) (by omega), odd_gl]) (by rw [s6, hR])
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := ride g I tr r1.bal (r2.trans hp.symm) (r3.trans hd.symm)
    (fun e he => ((r1.inner e he).trans (s4 e he)).trans (a e he))
  have Fq : F q = F σ := (q2.trans r1.F).trans Fs
  have Rq : res w t q = res w t σ + - A w t i := by rw [q7, r4, s5]; abel
  refine ⟨fun f => Carry.free q1 (by rw [q3, q4]; exact f) q5 Fq Rq, ?_⟩
  intro j j0 j1 hp' hd'
  refine ⟨fun h' => (exitA g I q1 j0 j1 (q3.trans hp') (q4.trans hd') ?_ ?_).after q5 Fq Rq,
    fun h' => (exitB g I q1 j0 j1 (q3.trans hp') (q4.trans hd') ?_ ?_).after q5 Fq Rq⟩
  · rw [q6, r5 _ (by omega) (by omega), s7 _ (by omega) (by omega),
      show 2*j-1-1 = 2*j-2 by ring, even_gl]
  · intro hj; rw [q6, r5 _ (by omega) (by omega), s7 _ (by omega) (by omega), odd_gl]
  · rw [q6, r5 _ (by omega) (by omega), s8 _ (by omega) (by omega), odd_gl]
  · rw [q6, r5 _ (by omega) (by omega), s8 _ (by omega) (by omega), even_gl]

/-- The right entry at port `i`, followed by the trip. -/
theorem right_entry (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m)
    (i0 : 0 ≤ i) (i1 : i ≤ t) (hp : T.pos = (i, t+1-i)) (hd : T.dir = .E)
    (tr : Trip w (Tri (t+1) m) T T') (h : Bal w c σ) (b : Bd t m σ.pos σ.dir)
    (a : ∀ e, Tri (t+1) m e → σ.phase e = T.phase e) :
    (¬ Tri t m (read T') → Carry w c t m F σ T' (A w t i)) ∧
    ∀ j, 1 ≤ j → j ≤ t+1 → T'.pos = (j, t+1-j) → T'.dir = .W →
      (i + 2 ≤ j → Carry w c t m F σ T' (A w t i + B w t j)) ∧
      (j ≤ i → Carry w c t m F σ T' (A w t i + - B w t j)) := by
  obtain ⟨p, hL, _⟩ := exists_L g 0
  obtain ⟨s, s1, s2, s3, s4, s5, s6, s7, s8⟩ := arrange g I tm h b 0 (Adm w t).zero_mem
    (i, t-i) .E (bd_u _) (2*i) p (by omega)
  rw [add_zero] at s5
  have Fs : F s = F σ := only_res g I t0 tm h s1 b (by rw [s2, s3]; exact bd_u _) s4 s5
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := enterR g I s1 i0 i1 s2 s3
    (by rw [s7 _ (by omega) (by omega), add_sub_cancel_right, gl_even]) (by rw [s6, hL])
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := ride g I tr r1.bal (r2.trans hp.symm) (r3.trans hd.symm)
    (fun e he => ((r1.inner e he).trans (s4 e he)).trans (a e he))
  have Fq : F q = F σ := (q2.trans r1.F).trans Fs
  have Rq : res w t q = res w t σ + A w t i := by rw [q7, r4, s5]
  have un : ∀ k, ¬ (k = 2*i ∨ k = 2*i+1) → sh t q k = sh t s k := fun k hk => by
    rw [q6, r5, ite_eq_right hk, add_zero]
  refine ⟨fun f => Carry.free q1 (by rw [q3, q4]; exact f) q5 Fq Rq, ?_⟩
  intro j j0 j1 hp' hd'
  refine ⟨fun h' => (exitA g I q1 j0 j1 (q3.trans hp') (q4.trans hd') ?_ ?_).after q5 Fq Rq,
    fun h' => (exitB g I q1 j0 j1 (q3.trans hp') (q4.trans hd') ?_ ?_).after q5 Fq Rq⟩
  · rw [un _ (by omega), s7 _ (by omega) (by omega), show 2*j-1-1 = 2*j-2 by ring, even_gl]
  · intro hj; rw [un _ (by omega), s7 _ (by omega) (by omega), odd_gl]
  · rw [un _ (by omega), s8 _ (by omega) (by omega), odd_gl]
  · rw [un _ (by omega), s8 _ (by omega) (by omega), even_gl]

/-- Step 4: an excursion of the inner window shifts the residues by an amount that does not
depend on them. -/
theorem shift (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m)
    (inn : Tri (t+1) m (read T)) (ent : ¬ Tri (t+1) m (edge T.pos T.dir.ccw))
    (tr : Trip w (Tri (t+1) m) T T') : ∃ x : Res w, ∀ σ, Bal w c σ → Bd t m σ.pos σ.dir →
      (∀ e, Tri (t+1) m e → σ.phase e = T.phase e) → Carry w c t m F σ T' x := by
  rcases entry_pose inn ent with hb | ⟨i, i0, i1, hp, hd⟩
  · have K : ∀ σ, Bal w c σ → Bd t m σ.pos σ.dir →
        (∀ e, Tri (t+1) m e → σ.phase e = T.phase e) → ∃ q, Bal w c q ∧ F q = F σ ∧
        q.pos = T'.pos ∧ q.dir = T'.dir ∧ (∀ e, Tri (t+1) m e → q.phase e = T'.phase e) ∧
        res w t q = res w t σ + 0 ∧ ∀ k, 0 < k → k ≤ 2*t+1 → w (sh t q k) = gl (k-1) := by
      intro σ h b a
      obtain ⟨s, s1, s2, s3, s4, s5, s6, s7, s8⟩ := arrange g I tm h b 0 (Adm w t).zero_mem
        T.pos T.dir hb 0 0 (by omega)
      have Fs : F s = F σ := only_res g I t0 tm h s1 b (by rw [s2, s3]; exact hb) s4
        (by rw [s5, add_zero])
      obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := ride g I tr s1 s2 s3
        (fun e he => (s4 e he).trans (a e he))
      exact ⟨q, q1, q2.trans Fs, q3, q4, q5, q7.trans s5, fun k h0 h1 => by rw [q6, s7 k h0 h1]⟩
    rcases exit_pose inn tr with f | ⟨j, j0, j1, hp', hd'⟩
    · refine ⟨0, fun σ h b a => ?_⟩
      obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := K σ h b a
      exact Carry.free q1 (by rw [q3, q4]; exact f) q5 q2 q6
    · refine ⟨0 + B w t j, fun σ h b a => ?_⟩
      obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := K σ h b a
      refine (exitA g I q1 j0 j1 (q3.trans hp') (q4.trans hd') ?_ ?_).after q5 q2 q6
      · rw [q7 _ (by omega) (by omega), show 2*j-1-1 = 2*j-2 by ring, even_gl]
      · intro hj; rw [q7 _ (by omega) (by omega), odd_gl]
  · rcases exit_pose inn tr with f | ⟨j, j0, j1, hp', hd'⟩
    · exact ⟨_, fun σ h b a => (left_entry g I t0 tm i0 i1 hp hd tr h b a).1 f⟩
    · rcases lt_trichotomy i j with h' | h' | h'
      · exact ⟨_, fun σ h b a => ((left_entry g I t0 tm i0 i1 hp hd tr h b a).2 j j0 j1 hp' hd').1
          (by omega)⟩
      · exact ⟨_, fun σ h b a => ((right_entry g I t0 tm i0 i1 hp hd tr h b a).2 j j0 j1 hp' hd').2
          (by omega)⟩
      · exact ⟨_, fun σ h b a => ((left_entry g I t0 tm i0 i1 hp hd tr h b a).2 j j0 j1 hp' hd').2
          (by omega)⟩

end port

/-! ## The last layer -/

/-- When the window is a single zigzag, each place can advance without changing lower places. -/
theorem last_advance (g : Good w) (I : Inv w c (Tri t (t+1)) F) (k : ℤ) (h0 : 0 ≤ k)
    (h1 : k ≤ 2*t+1) (s : State n) (h : Bal w c s) (b : Bd t (t+1) s.pos s.dir) :
    ∃ s', Bal w c s' ∧ Bd t (t+1) s'.pos s'.dir ∧ F s' = F s ∧ sh t s' k = sh t s k + 1 ∧
      ∀ j, 0 ≤ j → j < k → sh t s' j = sh t s j := by
  have tm : t < t+1 := by omega
  have odd : ∀ i, 0 ≤ i → i ≤ t → ∀ s : State n, Bal w c s → Bd t (t+1) s.pos s.dir →
      ∃ s', Bal w c s' ∧ Bd t (t+1) s'.pos s'.dir ∧ F s' = F s ∧
        sh t s' (2*i+1) = sh t s (2*i+1) + 1 ∧ ∀ j, 0 ≤ j → j < 2*i+1 → sh t s' j = sh t s j := by
    intro i i0 i1 s h b
    obtain ⟨r, r1, r2, r3, r4, r5⟩ : ∃ r, Q w c t (t+1) F s r ∧ r.pos = (i+1, t-i) ∧ r.dir = .N ∧
        sh t r (2*i+1) = sh t s (2*i+1) + 1 ∧ ∀ j, 0 ≤ j → j < 2*i+1 → sh t r j = sh t s j := by
      rcases l : w (sh t s (2*i+1)) with _ | _
      · obtain ⟨r, rc, rp, rd, rs⟩ := to_pose g I tm h b (i+1, t-i) .W
          (by simp only [Bd, Tri, edge, Dir.ccw]; omega)
        have e1 : read r = sE t (2*i+1) := by rw [read_eq rp rd, sE_odd]; simp [edge]
        obtain ⟨q1, s1, _⟩ := shell_step g I rc.bal (k := 2*i+1) (by omega) e1
        obtain ⟨p1, p1'⟩ := walk_R rp rd e1 (by rw [rs _ (by omega) (by omega)]; exact l)
        exact ⟨_, rc.toQ.trans q1, p1, p1', by rw [s1, rs _ (by omega) (by omega)]; simp,
          fun j j0 j1 => by rw [s1, rs _ j0 (by omega), ite_eq_right (by omega), add_zero]⟩
      · obtain ⟨r, rc, rp, rd, rs⟩ := to_pose g I tm h b (i, t-i) .E (bd_u i)
        have e1 : read r = sE t (2*i+1) := by rw [read_eq rp rd, sE_odd]; rfl
        obtain ⟨q1, s1, _⟩ := shell_step g I rc.bal (k := 2*i+1) (by omega) e1
        obtain ⟨p1, p1'⟩ := walk_L rp rd e1 (by rw [rs _ (by omega) (by omega)]; exact l)
        exact ⟨_, rc.toQ.trans q1, p1, p1', by rw [s1, rs _ (by omega) (by omega)]; simp,
          fun j j0 j1 => by rw [s1, rs _ j0 (by omega), ite_eq_right (by omega), add_zero]⟩
    by_cases hi : i = t
    · exact ⟨r, r1.bal, by rw [r2, r3]; simp only [Bd, Tri, edge, Dir.ccw]; omega, r1.F, r4, r5⟩
    · have e2 : read r = sE t (2*(i+1)) := by
        rw [read_eq r2 r3, sE_even]; simp [edge]; omega
      obtain ⟨q2, s2, _⟩ := shell_step g I r1.bal (k := 2*(i+1)) (by omega) e2
      refine ⟨_, q2.bal, ?_, q2.F.trans r1.F, by rw [s2, ite_eq_right (by omega), add_zero, r4],
        fun j j0 j1 => by rw [s2, ite_eq_right (by omega), add_zero, r5 j j0 j1]⟩
      rcases l : w (sh t r (2*(i+1))) with _ | _
      · obtain ⟨p, p'⟩ := walk_R r2 r3 e2 l
        rw [p, p']; simp only [Bd, Tri, edge, Dir.cw]; omega
      · obtain ⟨p, p'⟩ := walk_L r2 r3 e2 l
        rw [p, p']; simp only [Bd, Tri, edge, go, Dir.ccw]; omega
  rcases even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨q, ⟨r, r1, r2, r3, r4, r5⟩, hq⟩ := reach (w := w)
      (P := fun q => ∃ r, Bal w c r ∧ Bd t (t+1) r.pos r.dir ∧ F r = F s ∧ sh t r (2*i+1) = q ∧
        ∀ j, 0 ≤ j → j < 2*i+1 → sh t r j = sh t s j) .L
      (by obtain ⟨p, hp⟩ := exists_R g; exact ⟨p, by simp [hp]⟩)
      (by rintro _ ⟨r, r1, r2, r3, rfl, r5⟩ _
          obtain ⟨r', a1, a2, a3, a4, a5⟩ := odd i (by omega) (by omega) r r1 r2
          exact ⟨r', a1, a2, a3.trans r3, a4, fun j j0 j1 => (a5 j j0 j1).trans (r5 j j0 j1)⟩)
      (sh t s (2*i+1)) ⟨s, h, b, rfl, rfl, fun _ _ _ => rfl⟩
    rw [ne_L, ← r4] at hq
    obtain ⟨p, pc, pp, pd, ps⟩ := to_pose g I tm r1 r2 (i, t-i) .E (bd_u i)
    have e1 : read p = sE t (2*i+1) := by rw [read_eq pp pd, sE_odd]; rfl
    obtain ⟨q1, s1, _⟩ := shell_step g I pc.bal (k := 2*i+1) (by omega) e1
    obtain ⟨p1, p1'⟩ := walk_R pp pd e1 (by rw [ps _ (by omega) (by omega)]; exact hq)
    have e2 : read (step w p) = sE t (2*i) := by rw [read_eq p1 p1', sE_even]; rfl
    obtain ⟨q2, s2, _⟩ := shell_step g I q1.bal (k := 2*i) (by omega) e2
    refine ⟨_, q2.bal, ?_, ((pc.toQ.trans q1).trans q2).F.trans r3, ?_, ?_⟩
    · rcases l : w (sh t (step w p) (2*i)) with _ | _
      · obtain ⟨z, z'⟩ := walk_R p1 p1' e2 l
        rw [z, z']; simp only [Bd, Tri, edge, Dir.cw]; omega
      · obtain ⟨z, z'⟩ := walk_L p1 p1' e2 l
        rw [z, z']; simp only [Bd, Tri, edge, go, Dir.cw, Dir.ccw]; omega
    · rw [s2, s1, ps _ h0 (by omega), r5 _ h0 (by omega)]; simp
    · intro j j0 j1
      rw [s2, s1, ps _ j0 (by omega), r5 _ j0 (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]; simp
  · exact odd i (by omega) (by omega) s h b

/-- Step 2: on a single zigzag, `F` is constant at poses next to a free edge. -/
theorem last_outer (g : Good w) (I : Inv w c (Tri t (t+1)) F) {s s' : State n} (h : Bal w c s)
    (h' : Bal w c s') (b : Bd t (t+1) s.pos s.dir) (b' : Bd t (t+1) s'.pos s'.dir) :
    F s' = F s := by
  have Z : ∀ s : State n, Bal w c s → Bd t (t+1) s.pos s.dir → ∀ N : ℕ, (N : ℤ) ≤ 2*t+2 →
      ∃ r, Bal w c r ∧ Bd t (t+1) r.pos r.dir ∧ F r = F s ∧ ∀ k : ℤ, 0 ≤ k → k < N → sh t r k = 0 := by
    intro s h b N
    induction N with
    | zero => intro _; exact ⟨s, h, b, rfl, fun k h1 h2 => by simp at h2; omega⟩
    | succ N ih =>
      intro hN; push_cast at hN ⊢
      obtain ⟨r, r1, r2, r3, r4⟩ := ih (by omega)
      obtain ⟨q, q1, q2, q3, q4, q5⟩ := reach_all
        (P := fun q => ∃ r', Bal w c r' ∧ Bd t (t+1) r'.pos r'.dir ∧ F r' = F r ∧ sh t r' N = q ∧
          ∀ j, 0 ≤ j → j < (N:ℤ) → sh t r' j = sh t r j)
        (by rintro _ ⟨r', a1, a2, a3, rfl, a5⟩
            obtain ⟨p, b1, b2, b3, b4, b5⟩ := last_advance g I N (by omega) (by omega) r' a1 a2
            exact ⟨p, b1, b2, b3.trans a3, b4, fun j j0 j1 => (b5 j j0 j1).trans (a5 j j0 j1)⟩)
        (sh t r N) ⟨r, r1, r2, rfl, rfl, fun _ _ _ => rfl⟩ 0
      refine ⟨q, q1, q2, q3.trans r3, fun k h1 h2 => ?_⟩
      by_cases e : k = N
      · rw [e]; exact q4
      · rw [q5 k h1 (by omega)]; exact r4 k h1 (by omega)
  by_cases t0 : 0 ≤ t
  · obtain ⟨r, r1, r2, r3, r4⟩ := Z s h b (2*t+2).toNat (by omega)
    obtain ⟨q, q1, q2, q3, q4⟩ := Z s' h' b' (2*t+2).toNat (by omega)
    rw [← r3, ← q3]
    refine outer g I r q r1 q1 r2 q2 fun e he => ?_
    rcases tri_split he with he | ⟨k, k0, k1, rfl⟩
    · simp only [Tri] at he; omega
    · exact (q4 k k0 (by omega)).trans (r4 k k0 (by omega)).symm
  · exact outer g I s s' h h' b b' fun e he => by simp only [Tri] at he; omega

end lift
end I55
