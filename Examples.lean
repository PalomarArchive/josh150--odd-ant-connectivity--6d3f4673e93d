module
public import I55Ant
@[expose] public section
open I55

/-- The cyclic word RLL. -/
def rll : ZMod 3 → Letter := fun q => if q = 0 then .R else .L
theorem rll_ok : 0 < count rll .L 3 ∧ Even (count rll .L 3) ∧ Odd (count rll .R 3) := by decide
example (C : Finset Vertex) (h : Odd C.card) (W : Finset Edge) (z z' : WindowState 3 W)
    (a : Possible rll C W z) (b : Possible rll C W z') : Linked rll C W z z' :=
  I55.main 3 rll rll_ok.1 rll_ok.2.1 rll_ok.2.2 C h W z z' a b
#print axioms rll_ok
