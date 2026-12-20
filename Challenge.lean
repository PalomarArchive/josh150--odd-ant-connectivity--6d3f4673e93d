module

public import I55AntModel
@[expose] public section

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
/-- Possible states exist on every finite grid-site window. -/
theorem exists_ant_possible [NeZero n] (side : Side) (hp : 0 < count w side.even n)
    (he : Even (count w side.even n)) (ho : Odd (count w side.odd n)) (o : ℤ × ℤ)
    (C W : Finset (ℤ × ℤ)) : ∃ z : AntWindow n W, AntPossible w side o C W z := by sorry
end I55
