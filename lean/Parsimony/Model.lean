module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Model

Start of the formalization. Trees, the parsimony score and the conjecture follow in a later change.
-/

@[expose] public section

namespace Parsimony

/-- A binary character on the taxon set `X`: every taxon gets one of two states. -/
abbrev Character (X : Type*) := X → Bool

end Parsimony
