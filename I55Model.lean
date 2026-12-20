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
