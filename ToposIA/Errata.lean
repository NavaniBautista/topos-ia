import ToposIA.Site

/-!
# Errata of Belfiore–Bennequin §1

On the residual network `res` of `ToposIA.Site` (layers `0 → 1 → 2`, and `0, 2 → 3`):

* `not_thin`: in the *free* category on `Γ̄` the category `C_X` is not thin, so the site must be read as a poset
  (which is what `ToposIA.Site` does);
* `not_irreducible`, `not_joined_minimal`: two clauses of Thm 1.2 are false as stated.
-/

open Relation

namespace Γ

/-- The free quiver of Γ̄ (only used for `not_thin`; local, so it never clashes with the poset). -/
@[reducible] def freeQuiver : Quiver (Fork res) := ⟨fun u v => PLift (E u v)⟩

attribute [local instance] freeQuiver

/-- An edge of Γ̄, checked by `decide`. -/
def e (u v : Fork res) (h : E u v := by decide) : u ⟶ v := ⟨h⟩

/-- Why C must be read as a poset: in the *free* category on Γ̄, C_X has two different arrows
from the tip `2` to the tang `3` (paths `3 → 3★ → 2` and `3 → 3★ → 1 → 2` in Γ̄), so it would
not be a poset, contrary to Prop. 1.1 (i). -/
theorem not_thin : ¬ Subsingleton (Quiver.Path A₃.1 x₂.1) := fun h => by
  have := congrArg Quiver.Path.length (h.elim
    ((Quiver.Path.nil.cons (e A₃.1 S₃)).cons (e S₃ x₂.1))
    (((Quiver.Path.nil.cons (e A₃.1 S₃)).cons (e S₃ x₁.1)).cons (e x₁.1 x₂.1)))
  simp at this

lemma x₂_lt_x₁ : x₂ < x₁ := lt_of_E (by decide)
lemma x₁_lt_A₃ : x₁ < A₃ :=
  lt_of_le_of_ne (.head (b := S₃) (by decide) (.single (by decide))) (by simp [x₁, A₃])

/-- Thm 1.2 claims "the tips and the tangs are joined by an irreducible arrow". The tip `2` of
the fork at `3` is not covered by the tang `A₃`: `2 < 1 < A₃`. -/
theorem not_irreducible : Tip (G := res) 2 ∧ ¬ x₂ ⋖ A₃ :=
  ⟨⟨3, by decide, c3⟩, fun h => h.2 x₂_lt_x₁ x₁_lt_A₃⟩

/-- Thm 1.2 claims X is made of trees rooted in the maximal points and "joined in the minimal
points". The point `1` lies in the trees of the two maximal points `0` and `A₃`, but it is not
minimal. -/
theorem not_joined_minimal :
    IsMax x₀ ∧ IsMax A₃ ∧ x₀ ≠ A₃ ∧ x₁ ≤ x₀ ∧ x₁ ≤ A₃ ∧ ¬ IsMin x₁ :=
  ⟨input_isMax (by decide) (by decide), tang_isMax, by simp [x₀, A₃],
   (lt_of_E (by decide)).le, x₁_lt_A₃.le, fun h => x₂_lt_x₁.not_ge (h x₂_lt_x₁.le)⟩

end Γ
