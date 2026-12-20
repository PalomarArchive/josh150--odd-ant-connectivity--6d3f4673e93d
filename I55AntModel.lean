module

public import I55Model
@[expose] public section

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
class. The source set `C` is a finite set of such faces. -/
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
