module

public import I55Main
public import I55AntModel
@[expose] public section

/-! # I55 for the ordinary ant on the sites of the grid, in both mirror images

`I55.main` is stated on the rotated face graph, where sites are edges. Here the same theorem is
stated for the ant itself: phases live on the sites `ℤ × ℤ`, the ant turns and steps forward. Words
whose even-count letter is `L` track the face on the ant's right, and words whose even-count letter
is `R` track the face on its left. Together these are all words of odd length with both letters. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace I55

variable {n : ℕ} (w : ZMod n → Letter)

/-! ## The rotated board, seen on the grid -/

/-- The face that a vertex of the rotated board stands for. -/
def faceOf (o : ℤ × ℤ) (v : Vertex) : ℤ × ℤ := (o.1 + v.1 + v.2, o.2 + v.2 - v.1)

/-- The site that an edge of the rotated board stands for. -/
def siteOf (o : ℤ × ℤ) (e : Edge) : ℤ × ℤ :=
  (o.1 + e.1 + e.2.1 + 1, o.2 + e.2.1 - e.1 + if e.2.2 then 1 else 0)

def edgeOf (o p : ℤ × ℤ) : Edge :=
  if (p.1 - o.1 + (p.2 - o.2)) % 2 = 0 then
    ((p.1 - o.1 - (p.2 - o.2))/2, (p.1 - o.1 + (p.2 - o.2))/2 - 1, true)
  else ((p.1 - o.1 - (p.2 - o.2) - 1)/2, (p.1 - o.1 + (p.2 - o.2) - 1)/2, false)

theorem edge_site (o : ℤ × ℤ) (e : Edge) : edgeOf o (siteOf o e) = e := by
  obtain ⟨x, y, b⟩ := e
  cases b <;> simp only [edgeOf, siteOf, ite_true, ite_false, Bool.false_eq_true]
  · rw [ite_eq_right (by omega)]; simp only [Prod.mk.injEq, and_true]; omega
  · rw [ite_eq_left (by omega)]; simp only [Prod.mk.injEq, and_true]; omega

theorem site_edge (o p : ℤ × ℤ) : siteOf o (edgeOf o p) = p := by
  obtain ⟨x, y⟩ := p
  unfold edgeOf; split <;> simp only [siteOf, ite_true, ite_false, Bool.false_eq_true, Prod.mk.injEq] at * <;>
    omega

/-- The ant that a state of the rotated board stands for. -/
def antOf (o : ℤ × ℤ) (s : State n) : Ant n :=
  ⟨fun p => s.phase (edgeOf o p), siteOf o (edge s.pos s.dir), s.dir⟩

theorem antOf_step (o : ℤ × ℤ) (s : State n) : move w (antOf o s) = antOf o (step w s) := by
  obtain ⟨p, ⟨x, y⟩, d⟩ := s
  simp only [move, antOf, step, edge_site]
  congr 1
  · funext q
    by_cases h : q = siteOf o (edge (x, y) d)
    · rw [h, Function.update_self, edge_site, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne]
      intro h'; apply h; rw [← h', site_edge]
  · cases w (p (edge (x, y) d)) <;> cases d <;>
      simp [go, edge, siteOf, Letter.turn, Dir.cw, Dir.ccw] <;> omega
  · cases w (p (edge (x, y) d)) <;> rfl

theorem tracked_antOf (o : ℤ × ℤ) (s : State n) :
    tracked .right (antOf o s).site (antOf o s).heading = faceOf o s.pos := by
  obtain ⟨p, ⟨x, y⟩, d⟩ := s
  cases d <;> simp [antOf, siteOf, edge, tracked, faceOf] <;> omega

theorem faceOf_inj {o : ℤ × ℤ} {u v : Vertex} : faceOf o u = faceOf o v ↔ u = v := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v; simp only [faceOf, Prod.mk.injEq]; omega

theorem color_faceOf (o : ℤ × ℤ) (f : ℤ × ℤ) : SameColor o f ↔ ∃ v, faceOf o v = f := by
  obtain ⟨a, b⟩ := f
  constructor
  · intro h; simp only [SameColor] at h
    refine ⟨((a - o.1 - (b - o.2))/2, (a - o.1 + (b - o.2))/2), ?_⟩
    simp only [faceOf, Prod.mk.injEq]; omega
  · rintro ⟨⟨x, y⟩, h⟩; simp only [faceOf, Prod.mk.injEq] at h; simp only [SameColor]; omega

theorem filter_four {α : Type*} (p : α → Prop) [DecidablePred p] (a b c d : α) :
    ([a, b, c, d].filter fun x => p x).length = (if p a then 1 else 0) + (if p b then 1 else 0) +
      (if p c then 1 else 0) + if p d then 1 else 0 := by
  by_cases h1 : p a <;> by_cases h2 : p b <;> by_cases h3 : p c <;> by_cases h4 : p d <;>
    simp [h1, h2, h3, h4]

theorem corners_antOf (o : ℤ × ℤ) (s : State n) (v : Vertex) :
    markedCorners w .right (antOf o s) (faceOf o v) = markedDegree w s v := by
  obtain ⟨x, y⟩ := v
  have c1 : edgeOf o (o.1 + x + y, o.2 + y - x) = edge (x, y) .N := by
    rw [← edge_site o (edge (x, y) .N)]; congr 1; simp [siteOf, edge]; omega
  have c2 : edgeOf o (o.1 + x + y + 1, o.2 + y - x) = edge (x, y) .E := by
    rw [← edge_site o (edge (x, y) .E)]; congr 1; simp [siteOf, edge]
  have c3 : edgeOf o (o.1 + x + y + 1, o.2 + y - x + 1) = edge (x, y) .S := by
    rw [← edge_site o (edge (x, y) .S)]; congr 1
  have c4 : edgeOf o (o.1 + x + y, o.2 + y - x + 1) = edge (x, y) .W := by
    rw [← edge_site o (edge (x, y) .W)]; congr 1; simp [siteOf, edge]; omega
  unfold markedCorners markedDegree
  rw [filter_four (fun d => Marked w (s.phase (edge (x, y) d)))]
  simp only [faceOf]
  rw [filter_four (fun p => Odd (count w Side.right.even ((antOf o s).phase p).val))]
  simp only [antOf, c1, c2, c3, c4, Side.even, Marked]

theorem charge_antOf (o : ℤ × ℤ) (C : Finset (ℤ × ℤ)) (s : State n) :
    AntCharge w .right o C (antOf o s) ↔
      ∀ v, faceOf o v ∈ C ↔ Xor (Odd (markedDegree w s v)) (v = s.pos) := by
  unfold AntCharge
  rw [tracked_antOf]
  constructor
  · rintro ⟨_, h⟩ v
    have := h (faceOf o v) ((color_faceOf o _).mpr ⟨v, rfl⟩)
    rwa [corners_antOf, faceOf_inj] at this
  · intro h
    refine ⟨(color_faceOf o _).mpr ⟨_, rfl⟩, fun f hf => ?_⟩
    obtain ⟨v, rfl⟩ := (color_faceOf o f).mp hf
    rw [corners_antOf, faceOf_inj]; exact h v

theorem antOf_surj (o : ℤ × ℤ) (s : Ant n) (h : SameColor o (tracked .right s.site s.heading)) :
    ∃ r : State n, antOf o r = s := by
  obtain ⟨v, hv⟩ := (color_faceOf o _).mp h
  refine ⟨⟨fun e => s.phase (siteOf o e), v, s.heading⟩, ?_⟩
  obtain ⟨p, ⟨x, y⟩, d⟩ := s
  obtain ⟨a, b⟩ := v
  simp only [antOf, site_edge, Ant.mk.injEq, true_and, and_true]
  cases d <;> simp only [tracked, faceOf, Prod.mk.injEq] at hv <;>
    simp [siteOf, edge] <;> omega

/-! ## The mirror image -/

def Letter.swap : Letter → Letter | .R => .L | .L => .R
def Dir.flip : Dir → Dir | .N => .N | .E => .W | .S => .S | .W => .E

/-- Reflect east and west. -/
def mirror (s : Ant n) : Ant n :=
  ⟨fun p => s.phase (-p.1, p.2), (-s.site.1, s.site.2), s.heading.flip⟩

theorem mirror_mirror (s : Ant n) : mirror (mirror s) = s := by
  obtain ⟨p, ⟨x, y⟩, d⟩ := s; cases d <;> simp [mirror, Dir.flip]

theorem mirror_move (s : Ant n) : move w (mirror s) = mirror (move (fun q => (w q).swap) s) := by
  obtain ⟨p, ⟨x, y⟩, d⟩ := s
  simp only [move, mirror, neg_neg]
  congr 1
  · funext q
    by_cases h : q = (-x, y)
    · rw [h]; simp
    · rw [Function.update_of_ne h, Function.update_of_ne]
      rintro h'; apply h; simp only [Prod.mk.injEq] at h'; exact Prod.ext (by simp; omega) h'.2
  · cases w (p (x, y)) <;> cases d <;>
      simp [go, Letter.turn, Letter.swap, Dir.cw, Dir.ccw, Dir.flip] <;> omega
  · cases w (p (x, y)) <;> cases d <;> rfl

/-- The mirror image of a face. -/
def flipFace (f : ℤ × ℤ) : ℤ × ℤ := (-f.1 - 1, f.2)

theorem flip_flip (f : ℤ × ℤ) : flipFace (flipFace f) = f := by simp [flipFace]
theorem flip_inj {f g : ℤ × ℤ} : flipFace f = flipFace g ↔ f = g :=
  ⟨fun h => by rw [← flip_flip f, h, flip_flip], fun h => by rw [h]⟩
theorem flip_color {f g : ℤ × ℤ} : SameColor (flipFace f) (flipFace g) ↔ SameColor f g := by
  simp only [SameColor, flipFace]; omega

theorem tracked_mirror (s : Ant n) : tracked .left (mirror s).site (mirror s).heading =
    flipFace (tracked .right s.site s.heading) := by
  obtain ⟨p, ⟨x, y⟩, d⟩ := s
  cases d <;> simp [mirror, Dir.flip, tracked, flipFace]

theorem count_swap (c : Letter) (k : ℕ) : count (fun q => (w q).swap) c k = count w c.swap k := by
  have : (fun j : ℕ => (w (j : ZMod n)).swap = c) = fun j : ℕ => w (j : ZMod n) = c.swap := by
    funext j; cases w (j : ZMod n) <;> cases c <;> simp [Letter.swap]
  unfold count; simp only [this]

theorem corners_mirror (s : Ant n) (f : ℤ × ℤ) : Odd (markedCorners w .left (mirror s) (flipFace f)) ↔
    Odd (markedCorners (fun q => (w q).swap) .right s f) := by
  obtain ⟨a, b⟩ := f
  unfold markedCorners
  simp only [flipFace]
  rw [filter_four (fun p => Odd (count w Side.left.even ((mirror s).phase p).val)),
    filter_four (fun p => Odd (count (fun q => (w q).swap) Side.right.even (s.phase p).val))]
  simp only [count_swap, mirror, Side.even, show Letter.L.swap = .R from rfl,
    show -(-a-1) = a+1 by ring, show -(-a-1+1) = a by ring]
  rw [show ∀ x y z u : ℕ, x + y + z + u = y + x + u + z by intros; ring]

theorem charge_mirror (o : ℤ × ℤ) (C : Finset (ℤ × ℤ)) (s : Ant n) :
    AntCharge w .left (flipFace o) (C.image flipFace) (mirror s) ↔
      AntCharge (fun q => (w q).swap) .right o C s := by
  have inC : ∀ f, flipFace f ∈ C.image flipFace ↔ f ∈ C := fun f => by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨g, hg, e⟩ => flip_inj.mp e ▸ hg, fun h => ⟨f, h, rfl⟩⟩
  unfold AntCharge
  rw [tracked_mirror, flip_color]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h (flipFace f) (flip_color.mpr hf)
    rwa [inC, corners_mirror, flip_inj] at this
  · have := h (flipFace f) (by rw [← flip_flip f] at hf; exact flip_color.mp hf)
    rw [← corners_mirror, flip_flip, ← inC, flip_flip] at this
    rw [this, ← flip_inj, flip_flip]

/-! ## The theorem -/

/-- A way to read ant states as states of the rotated board gives the theorem for the ant. -/
theorem transfer [NeZero n] {v : ZMod n → Letter} (g : Good v) (odd : Odd (count v .R n))
    (side : Side) (o : ℤ × ℤ) (C W : Finset (ℤ × ℤ)) (D : Vertex → Prop) [DecidablePred D]
    (f : State n → Ant n) (E : ℤ × ℤ → Edge)
    (st : ∀ s, move w (f s) = f (step v s))
    (ch : ∀ s, AntCharge w side o C (f s) ↔ ∀ u, D u ↔ Xor (Odd (markedDegree v s u)) (u = s.pos))
    (sj : ∀ s, AntCharge w side o C s → ∃ r, f r = s)
    (ph : ∀ s p, (f s).phase p = s.phase (E p))
    (ps : ∀ s s', s'.pos = s.pos → s'.dir = s.dir →
      (f s').site = (f s).site ∧ (f s').heading = (f s).heading)
    (z z' : AntWindow n W) (h : AntPossible w side o C W z) (h' : AntPossible w side o C W z') :
    AntLinked w side o C W z z' := by
  obtain ⟨_, hs, es⟩ := h
  obtain ⟨_, hs', es'⟩ := h'
  obtain ⟨s, rfl⟩ := sj _ hs
  obtain ⟨s', rfl⟩ := sj _ hs'
  have I : Inv v (fun x y => if D (x, y) then 1 else 0) (fun e => e ∈ W.image E)
      (fun s => AntLinked w side o C W z (antLook W (f s))) := by
    constructor
    · intro s h
      have l : AntLinked w side o C W (antLook W (f s)) (antLook W (f (step v s))) :=
        .rel _ _ ⟨f s, (ch s).mpr ((charge_iff' v D s).mpr h), rfl, by rw [st]⟩
      exact propext ⟨fun a => a.trans _ _ _ l.symm, fun a => a.trans _ _ _ l⟩
    · intro s s' _ _ p d a
      have : antLook W (f s') = antLook W (f s) := by
        obtain ⟨p1, p2⟩ := ps s s' p d
        simp only [antLook, p1, p2, AntWindow.mk.injEq, and_true]
        funext q; rw [ph, ph]; exact a _ (Finset.mem_image_of_mem _ q.2)
      simp only [this]
  have := const_finite g odd _ _ _ I s s' ((charge_iff' v D s).mp ((ch s).mp hs))
    ((charge_iff' v D s').mp ((ch s').mp hs'))
  simp only [es, es'] at this
  rw [this]
  exact .refl z

/-- **I55 for the ant on grid sites**, for words whose even-count letter is `L` and, in mirror
image, for words whose even-count letter is `R`. -/
theorem ant_main : AntStatement := by
  intro n _ w side hp he ho o C _ _ W z z' h h'
  cases side
  · refine transfer w ⟨hp, he, ho.pos⟩ ho .right o C W (fun v => faceOf o v ∈ C) (antOf o) (edgeOf o)
      (antOf_step w o) (charge_antOf w o C) (fun s h => antOf_surj o s h.1) (fun _ _ => rfl)
      (fun s s' p d => ?_) z z' h h'
    simp only [antOf, p, d, and_self]
  · have hc : ∀ s, AntCharge w .left o C (mirror s) ↔
        AntCharge (fun q => (w q).swap) .right (flipFace o) (C.image flipFace) s := fun s => by
      have := charge_mirror w (flipFace o) (C.image flipFace) s
      rwa [flip_flip, Finset.image_image, show flipFace ∘ flipFace = id from funext flip_flip,
        Finset.image_id] at this
    refine transfer w (v := fun q => (w q).swap)
      ⟨by rw [count_swap]; exact hp, by rw [count_swap]; exact he, by rw [count_swap]; exact ho.pos⟩
      (by rw [count_swap]; exact ho) .left o C W
      (fun v => faceOf (flipFace o) v ∈ C.image flipFace) (fun s => mirror (antOf (flipFace o) s))
      (fun p => edgeOf (flipFace o) (-p.1, p.2))
      (fun s => by rw [mirror_move, antOf_step])
      (fun s => by rw [hc, charge_antOf]) (fun s h => ?_) (fun _ _ => rfl)
      (fun s s' p d => ?_) z z' h h'
    · have k := (hc (mirror s)).mp (by rwa [mirror_mirror])
      obtain ⟨r, hr⟩ := antOf_surj _ _ k.1
      exact ⟨r, by rw [hr, mirror_mirror]⟩
    · simp only [mirror, antOf, p, d, and_self]

/-! ## The theorem is not empty -/

theorem count_succ' (c : Letter) (k : ℕ) :
    count w c (k+1) = count w c k + if w (k : ZMod n) = c then 1 else 0 := by
  unfold count; rw [Nat.count_succ]

theorem count_add (k : ℕ) : count w .L k + count w .R k = k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [count_succ', count_succ']
    cases w (k : ZMod n) <;> simp <;> omega

/-- Every word of odd length with both letters is covered, with exactly one choice of side. -/
theorem covers (hn : Odd n) (hL : 0 < count w .L n) (hR : 0 < count w .R n) :
    ∃! side : Side, 0 < count w side.even n ∧ Even (count w side.even n) ∧
      Odd (count w side.odd n) := by
  have e := count_add w n
  rw [← e, Nat.odd_add] at hn
  rcases Nat.even_or_odd (count w .L n) with h | h
  · refine ⟨.right, ⟨hL, h, ?_⟩, ?_⟩
    · rw [← Nat.not_even_iff_odd]; intro h'
      exact (Nat.not_odd_iff_even.mpr h) (hn.mpr h')
    · rintro (_ | _) ⟨_, _, h'⟩
      · rfl
      · exact absurd h (Nat.not_even_iff_odd.mpr h')
  · refine ⟨.left, ⟨hR, hn.mp h, h⟩, ?_⟩
    rintro (_ | _) ⟨_, h', _⟩
    · exact absurd h' (Nat.not_even_iff_odd.mpr h)
    · rfl

/-- For every source set and pose there is a charge state, so possible window states exist. -/
theorem exists_charge [NeZero n] (g : Good w) (C : Finset Vertex) (p : Vertex) (d : Dir) :
    ∃ s : State n, Charge w C s ∧ s.pos = p ∧ s.dir = d := by
  classical
  choose L hL using fun β => exists_L g β
  let r : ℤ → ℤ → ZMod 2 := fun x y => (if (x, y) ∈ C then 1 else 0) - if p = (x, y) then 1 else 0
  have row : ∀ y, ∃ q : ℤ → ZMod 2, ∀ x, q x = q (x-1) + r x y := by
    intro y
    obtain ⟨q, _, h1, h2⟩ := two_way (α := ZMod 2) (fun k a b => b = a + r (k+1) y)
      (fun k a b => b = a + r (k+1) y) (fun k a => ⟨_, rfl⟩) (fun k b => ⟨b - r (k+1) y, by ring⟩) 0 0
    refine ⟨q, fun x => ?_⟩
    have := (le_or_gt 0 (x-1)).elim (h1 (x-1)) (h2 (x-1))
    rwa [sub_add_cancel] at this
  choose q hq using row
  refine ⟨⟨fun e => if e.2.2 then L 0 else L (q e.2.1 e.1), p, d⟩, (charge_iff w C _).mpr ?_, rfl, rfl⟩
  intro x y
  simp only [ite_true, Bool.false_eq_true, ite_false, (hL _).2]
  rw [hq y x]; simp only [r]
  linear_combination (q y (x-1)) * two0

theorem exists_possible [NeZero n] (g : Good w) (C : Finset Vertex) (W : Finset Edge) :
    ∃ z : WindowState n W, Possible w C W z := by
  obtain ⟨s, h, _⟩ := exists_charge w g C (0, 0) .N; exact ⟨_, s, h, rfl⟩

set_option linter.unusedVariables false in
/-- The same for the ant, on either side, for sources of the selected color. The hypothesis `hC`
matches `ant_main`; the construction does not need it. -/
theorem exists_ant_possible [NeZero n] (side : Side) (hp : 0 < count w side.even n)
    (he : Even (count w side.even n)) (ho : Odd (count w side.odd n)) (o : ℤ × ℤ)
    (C W : Finset (ℤ × ℤ)) (hC : ∀ f ∈ C, SameColor o f) :
    ∃ z : AntWindow n W, AntPossible w side o C W z := by
  have R : ∀ (v : ZMod n → Letter) (g : Good v) (o : ℤ × ℤ) (C : Finset (ℤ × ℤ)),
      ∃ s, AntCharge v .right o C s := by
    intro v g o C
    obtain ⟨s, h, _⟩ := exists_charge v g
      ((C.image fun f => ((f.1 - o.1 - (f.2 - o.2))/2, (f.1 - o.1 + (f.2 - o.2))/2)).filter
        fun v => faceOf o v ∈ C) (0, 0) .N
    refine ⟨antOf o s, (charge_antOf v o C s).mpr fun u => ?_⟩
    rw [← h u, Finset.mem_filter, Finset.mem_image]
    refine ⟨fun h => ⟨⟨_, h, ?_⟩, h⟩, fun h => h.2⟩
    obtain ⟨a, b⟩ := u; simp only [faceOf, Prod.mk.injEq]; omega
  cases side
  · obtain ⟨s, h⟩ := R w ⟨hp, he, ho.pos⟩ o C; exact ⟨_, s, h, rfl⟩
  · obtain ⟨s, h⟩ := R (fun q => (w q).swap)
      ⟨by rw [count_swap]; exact hp, by rw [count_swap]; exact he, by rw [count_swap]; exact ho.pos⟩
      (flipFace o) (C.image flipFace)
    have := (charge_mirror w (flipFace o) (C.image flipFace) s).mpr h
    rw [flip_flip, Finset.image_image, show flipFace ∘ flipFace = id from funext flip_flip,
      Finset.image_id] at this
    exact ⟨_, _, this, rfl⟩

end I55
