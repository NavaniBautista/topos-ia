import ToposIA.Learning
import ToposIA.Information

/-!
# Logic ↔ information

A proposition `P` is also a partition of the samples, its **label** `labelOf P` (in `P` or not). The two readings of
a point `y` of the site meet here:

* `decided_iff_le_label`: `y` decides `P` iff the states of `y` refine the label of `P`;
* `condEnt_of_decided`, `mutualInfo_of_decided`: **if `y` decides `P`, it has full information about it**:
  `H(P | y) = 0` and `I(y ; P) = H(P)`. The proof is Shannon's chain rule (the cocycle), nothing else.
-/

namespace Γ

open VigneauxSite
open scoped Classical

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} [Fintype Ω] (ε : Ω → ∀ b, Input b → E b)

/-- The label of a proposition: the partition into `P` and `¬P`. -/
def labelOf (P : Set Ω) : Setoid Ω := Setoid.ker (· ∈ P)

omit [Fintype Ω] in
theorem decided_iff_le_label (y : X G) (P : Set Ω) :
    Decided f w ε y P ↔ states f w ε y ≤ labelOf P := by
  rw [decided_iff_separates]
  constructor
  · intro h ω ω' (e : obs f w ε y ω = obs f w ε y ω')
    show (ω ∈ P) = (ω' ∈ P)
    by_contra hne
    by_cases hω : ω ∈ P
    · have hω' : ω' ∉ P := fun h' => hne (by simp [hω, h'])
      exact h ω ω' hω hω' e
    · have hω' : ω' ∈ P := by by_contra h'; exact hne (by simp [hω, h'])
      exact h ω' ω hω' hω e.symm
  · intro h ω ω' hω hω' e
    have : (ω ∈ P) = (ω' ∈ P) := h e
    exact hω' (this ▸ hω)

/-- Conditioning on a finer partition leaves no uncertainty: `r ≤ L → H(L | r) = 0` (chain rule). -/
theorem condEnt_eq_zero {p : Ω → ℝ} (hp : IsLaw p) {r L : Setoid Ω} (h : r ≤ L) : condEnt p L r = 0 := by
  have := cocycle hp r L
  rw [inf_eq_left.2 h] at this
  unfold condEnt
  linarith

/-- **A point that decides `P` has full information about it**: `H(P | y) = 0`. -/
theorem condEnt_of_decided {p : Ω → ℝ} (hp : IsLaw p) {y : X G} {P : Set Ω} (hd : Decided f w ε y P) :
    condEnt p (labelOf P) (states f w ε y) = 0 :=
  condEnt_eq_zero hp ((decided_iff_le_label f w ε y P).1 hd)

/-- … equivalently `I(y ; P) = H(P)`. -/
theorem mutualInfo_of_decided {p : Ω → ℝ} (hp : IsLaw p) {y : X G} {P : Set Ω} (hd : Decided f w ε y P) :
    mutualInfo p (states f w ε y) (labelOf P) = Hs p (labelOf P) := by
  unfold mutualInfo
  rw [condEnt_of_decided f w ε hp hd, sub_zero]

end Γ
