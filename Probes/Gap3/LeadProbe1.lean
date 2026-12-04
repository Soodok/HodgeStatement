-- probe: is "sections of a sheaf at the empty open are a subsingleton" easy in Mathlib?
import Mathlib

open CategoryTheory TopologicalSpace

namespace Probe

variable {X : TopCat.{0}}

example (S : Sieve (⊥ : Opens X)) : S ∈ Opens.grothendieckTopology X (⊥ : Opens X) := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  exact absurd hx (by simp)

end Probe