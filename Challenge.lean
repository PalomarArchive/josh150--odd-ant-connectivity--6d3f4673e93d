module

public import Mathlib.Data.Nat.Count
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
@[expose] public section

/-! # I55: the ant, its window states, links, and the theorem statement

The board is a face graph, rotated so that its edges run north, east, south
and west. Vertices are points of `ℤ × ℤ`, with `x` growing east and `y` growing south. The sites
that carry phases are the *edges* of this graph. A pose is a vertex `H` (the tracked face) together
with the direction of the edge that is about to be read. -/

set_option autoImplicit false

namespace I55

/-- The two instructions. -/
inductive Letter | R | L
  deriving DecidableEq, Repr

/-- The four directions, in clockwise order. -/
inductive Dir | N | E | S | W
  deriving DecidableEq, Repr

/-- The next direction clockwise. -/
def Dir.cw : Dir → Dir | .N => .E | .E => .S | .S => .W | .W => .N

/-- The next direction counterclockwise. -/
def Dir.ccw : Dir → Dir | .N => .W | .E => .N | .S => .E | .W => .S

abbrev Vertex := ℤ × ℤ

/-- The neighbor of a vertex in a direction. -/
def go : Vertex → Dir → Vertex
  | (x, y), .N => (x, y - 1) | (x, y), .E => (x + 1, y)
  | (x, y), .S => (x, y + 1) | (x, y), .W => (x - 1, y)

/-- `(x, y, false)` is the edge from `(x, y)` to the east and `(x, y, true)` the one to the south.
Every edge of the square lattice is listed exactly once. -/
abbrev Edge := ℤ × ℤ × Bool

/-- The edge at a vertex in a direction. -/
def edge : Vertex → Dir → Edge
  | (x, y), .N => (x, y - 1, true) | (x, y), .E => (x, y, false)
  | (x, y), .S => (x, y, true) | (x, y), .W => (x - 1, y, false)

/-- A plane state: a phase modulo `n` on every edge, and the absolute pose. -/
structure State (n : ℕ) where
  phase : Edge → ZMod n
  pos : Vertex
  dir : Dir

variable {n : ℕ} (w : ZMod n → Letter)

/-- One ant step. The phase read advances by one. On `R` the ant stays at its vertex and next reads
the edge clockwise from this one. On `L` it crosses the edge, and at the far end it next reads the
edge clockwise from the one it crossed. -/
def step (s : State n) : State n :=
  { phase := Function.update s.phase (edge s.pos s.dir) (s.phase (edge s.pos s.dir) + 1)
    pos := match w (s.phase (edge s.pos s.dir)) with | .R => s.pos | .L => go s.pos s.dir
    dir := match w (s.phase (edge s.pos s.dir)) with | .R => s.dir.cw | .L => s.dir.ccw }

/-- How often the letter `c` occurs among the first `k` letters of the word, read cyclically. -/
def count (c : Letter) (k : ℕ) : ℕ := Nat.count (fun j : ℕ => w (j : ZMod n) = c) k

/-- A phase is marked when an odd number of `L`'s precede it in the word. -/
def Marked (q : ZMod n) : Prop := Odd (count w .L q.val)

instance (q : ZMod n) : Decidable (Marked w q) := by unfold Marked; infer_instance

/-- The number of marked edges at a vertex. -/
def markedDegree (s : State n) (v : Vertex) : ℕ :=
  ([Dir.N, .E, .S, .W].filter fun d => Marked w (s.phase (edge v d))).length

/-- The charge equation `∂A △ {H} = C`, where `A` is the set of marked edges and `∂A` the set of
vertices with an odd number of them. It is required at every vertex of the plane. -/
def Charge (C : Finset Vertex) (s : State n) : Prop :=
  ∀ v, v ∈ C ↔ Xor (Odd (markedDegree w s v)) (v = s.pos)

/-- A window state: the phases on a finite set of edges, and the absolute pose. -/
structure WindowState (n : ℕ) (W : Finset Edge) where
  phase : W → ZMod n
  pos : Vertex
  dir : Dir

/-- What a window shows of a plane state. -/
def look (W : Finset Edge) (s : State n) : WindowState n W :=
  ⟨fun e => s.phase e, s.pos, s.dir⟩

/-- A window state is possible if some plane state obeying the charge equation restricts to it. -/
def Possible (C : Finset Vertex) (W : Finset Edge) (z : WindowState n W) : Prop :=
  ∃ s, Charge w C s ∧ look W s = z

/-- `z → z'`: one ant step takes some plane state obeying the charge equation, with window state
`z`, to one with window state `z'`. -/
def Link (C : Finset Vertex) (W : Finset Edge) (z z' : WindowState n W) : Prop :=
  ∃ s, Charge w C s ∧ look W s = z ∧ look W (step w s) = z'

/-- Two window states are linked if a chain of such steps joins them, used in either direction. -/
def Linked (C : Finset Vertex) (W : Finset Edge) : WindowState n W → WindowState n W → Prop :=
  Relation.EqvGen (Link w C W)

/-- The statement of I55, for words with a positive even number of `L`'s and an odd number of
`R`'s. -/
def Statement : Prop :=
  ∀ (n : ℕ) [NeZero n] (w : ZMod n → Letter),
    0 < count w .L n → Even (count w .L n) → Odd (count w .R n) →
    ∀ (C : Finset Vertex), Odd C.card →
    ∀ (W : Finset Edge) (z z' : WindowState n W),
      Possible w C W z → Possible w C W z' → Linked w C W z z'

/-- The standing hypotheses on the word. Oddness of the number of `R`'s is kept separate. -/
structure Good : Prop where
  L_pos : 0 < count w .L n
  L_even : Even (count w .L n)
  R_pos : 0 < count w .R n

end I55

/-! # I55 for the ordinary ant on the sites of the grid, in both mirror images

`I55.main` is stated on the rotated face graph, where sites are edges. Here the same theorem is
stated for the ant itself: phases live on the sites `ℤ × ℤ`, the ant turns and steps forward. Words
whose even-count letter is `L` track the face on the ant's right, and words whose even-count letter
is `R` track the face on its left. Together these are all words of odd length with both letters. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace I55

/-! ## Definitions -/

/-- The ant: a phase at every site, the site it is at before turning, and the direction it
arrived in. East and south are positive. -/
structure Ant (n : ℕ) where
  phase : ℤ × ℤ → ZMod n
  site : ℤ × ℤ
  heading : Dir

variable {n : ℕ} (w : ZMod n → Letter)

/-- The heading after reading a letter. -/
def Letter.turn : Letter → Dir → Dir | .R => Dir.cw | .L => Dir.ccw

/-- One move: read the phase here, advance it by one, turn, and step forward. -/
def move (s : Ant n) : Ant n :=
  { phase := Function.update s.phase s.site (s.phase s.site + 1)
    site := go s.site ((w (s.phase s.site)).turn s.heading)
    heading := (w (s.phase s.site)).turn s.heading }

/-- On which side the tracked face lies. -/
inductive Side | right | left
  deriving DecidableEq, Repr

/-- The letter that must occur an even number of times. -/
def Side.even : Side → Letter | .right => .L | .left => .R
/-- The letter that must occur an odd number of times. -/
def Side.odd : Side → Letter | .right => .R | .left => .L

/-- The face beside the edge the ant arrived along. A face is named by its northwest corner. -/
def tracked : Side → ℤ × ℤ → Dir → ℤ × ℤ
  | .right, (x, y), .N => (x, y) | .right, (x, y), .E => (x-1, y)
  | .right, (x, y), .S => (x-1, y-1) | .right, (x, y), .W => (x, y-1)
  | .left, (x, y), .N => (x-1, y) | .left, (x, y), .E => (x-1, y-1)
  | .left, (x, y), .S => (x, y-1) | .left, (x, y), .W => (x, y)

/-- The number of corners of a face whose phase has an odd number of even-count letters before
it. -/
def markedCorners (side : Side) (s : Ant n) : ℤ × ℤ → ℕ := fun (a, b) =>
  ([(a, b), (a+1, b), (a+1, b+1), (a, b+1)].filter fun p =>
    Odd (count w side.even (s.phase p).val)).length

/-- Two faces of the same chessboard color. -/
def SameColor (f g : ℤ × ℤ) : Prop := (f.1 + f.2) % 2 = (g.1 + g.2) % 2

/-- The charge equation for the faces with the color of `o`. Choosing the color fixes the heading
class. Only faces of the color of `o` are constrained, so elements of `C` of the other color are
ignored. The theorems therefore require every element of the source set `C` to have that color. -/
def AntCharge (side : Side) (o : ℤ × ℤ) (C : Finset (ℤ × ℤ)) (s : Ant n) : Prop :=
  SameColor o (tracked side s.site s.heading) ∧ ∀ f, SameColor o f →
    (f ∈ C ↔ Xor (Odd (markedCorners w side s f)) (f = tracked side s.site s.heading))

/-- Phases at a finite set of sites, with the absolute pose. -/
structure AntWindow (n : ℕ) (W : Finset (ℤ × ℤ)) where
  phase : W → ZMod n
  site : ℤ × ℤ
  heading : Dir

def antLook (W : Finset (ℤ × ℤ)) (s : Ant n) : AntWindow n W :=
  ⟨fun p => s.phase p, s.site, s.heading⟩

def AntPossible (side : Side) (o : ℤ × ℤ) (C W : Finset (ℤ × ℤ)) (z : AntWindow n W) : Prop :=
  ∃ s, AntCharge w side o C s ∧ antLook W s = z

def AntLink (side : Side) (o : ℤ × ℤ) (C W : Finset (ℤ × ℤ)) (z z' : AntWindow n W) : Prop :=
  ∃ s, AntCharge w side o C s ∧ antLook W s = z ∧ antLook W (move w s) = z'

def AntLinked (side : Side) (o : ℤ × ℤ) (C W : Finset (ℤ × ℤ)) :
    AntWindow n W → AntWindow n W → Prop := Relation.EqvGen (AntLink w side o C W)

/-- I55 for the ant on grid sites, with its mirror image. -/
def AntStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (w : ZMod n → Letter) (side : Side),
    0 < count w side.even n → Even (count w side.even n) → Odd (count w side.odd n) →
    ∀ (o : ℤ × ℤ) (C : Finset (ℤ × ℤ)), (∀ f ∈ C, SameColor o f) → Odd C.card →
    ∀ (W : Finset (ℤ × ℤ)) (z z' : AntWindow n W),
      AntPossible w side o C W z → AntPossible w side o C W z' → AntLinked w side o C W z z'

end I55

set_option autoImplicit false

namespace I55

variable {n : ℕ} (w : ZMod n → Letter)

/-- Finite-window connectivity on the rotated face graph. -/
theorem main : Statement := by sorry
/-- Finite-window connectivity on grid sites, for both heading classes and mirror images. -/
theorem ant_main : AntStatement := by sorry
/-- Every mixed odd-length word has exactly one eligible side. -/
theorem covers (hn : Odd n) (hL : 0 < count w .L n) (hR : 0 < count w .R n) :
    ∃! side : Side, 0 < count w side.even n ∧ Even (count w side.even n) ∧
      Odd (count w side.odd n) := by sorry
/-- Possible states exist on every finite face-graph window. -/
theorem exists_possible [NeZero n] (g : Good w) (C : Finset Vertex) (W : Finset Edge) :
    ∃ z : WindowState n W, Possible w C W z := by sorry
/-- Possible states exist on every finite grid-site window, for every finite source set of faces
of the selected color. -/
theorem exists_ant_possible [NeZero n] (side : Side) (hp : 0 < count w side.even n)
    (he : Even (count w side.even n)) (ho : Odd (count w side.odd n)) (o : ℤ × ℤ)
    (C W : Finset (ℤ × ℤ)) (hC : ∀ f ∈ C, SameColor o f) :
    ∃ z : AntWindow n W, AntPossible w side o C W z := by sorry
end I55
