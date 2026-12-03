/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Star

/-!
# `TipNet`: the tang is not the limit of its tips

The network `tn`: `0 → 1`, `0 → 2`, `1 → 2`, `2 → 3`, `0 → 3`. Layer `2 = 0 ∧ 1` is convergent and
is itself a tip of the convergent layer `3`, whose tips are `0` and `2`.

* `tang_not_limit`: the compatible family "activity `true` at the tip `2`, `false` at the tip `0`"
  is not the restriction of any local forward pass at the tang of `3`: at the tang, `2` is computed
  from the other tip, and `true ≠ false ∧ false`. So the tang is **not** the limit of its tips,
  contrary to a reading of BB §1.3.
* `tang_to_star_not_surjective`: in the activity gavilla (`ToposIA.Star`), the restriction
  `S(A) → S(A★)` from the tang to the star is not surjective: `A★` is the bare limit over the tips,
  `A` that limit cut down by the layer equations among the tips.
-/

open CategoryTheory Opposite

namespace Γ

namespace TipNet

/-- The network `tn`: `0 → 1`, `0 → 2`, `1 → 2`, `2 → 3`, `0 → 3`. Layer `2` is convergent (from
`0, 1`) and is itself a tip of the convergent layer `3` (from `0, 2`). -/
abbrev tn : Γ := ofEdges 4 [(0, 1), (0, 2), (1, 2), (2, 3), (0, 3)] (by decide)

lemma conv_three : Conv (G := tn) 3 := by decide

/-- `1 = copy of 0`, `2 = 0 ∧ 1`, the rest constant. -/
def f (b : Fin 4) (_ : Unit) (ins : {b' // tn.adj b' b} → Bool) : Bool :=
  if h : b = 1 then ins ⟨0, h ▸ by decide⟩
  else if h2 : b = 2 then ins ⟨0, h2 ▸ by decide⟩ && ins ⟨1, h2 ▸ by decide⟩ else false

/-- Below the tip `2` there is only `2`. -/
lemma le_two {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 2) : b = 2 :=
  eq_of_le_lpt (by unfold Conv; decide) h

/-- Below the tip `0` there are only `0` and its copy `1`. -/
lemma le_zero {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 0) : b = 0 ∨ b = 1 := by
  rcases le_lpt_cases h with rfl | ⟨d, e, hd, h'⟩
  · exact .inl rfl
  · obtain rfl : d = 1 :=
      (by unfold Conv; decide : ∀ d : Fin 4, tn.adj 0 d → ¬ Conv (G := tn) d → d = 1) d e hd
    exact .inr (eq_of_le_lpt (by unfold Conv; decide) h')

lemma two_le_tang : lpt (G := tn) 2 ≤ tang conv_three := tip_le_tang conv_three (by decide)
lemma zero_le_tang : lpt (G := tn) 0 ≤ tang conv_three := tip_le_tang conv_three (by decide)

/-- The tip `2` with activity `true`. -/
def tipTwoPass : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 2) :=
  ⟨fun _ => true, fun b hin => by
    obtain ⟨b, hb⟩ := b
    obtain rfl := le_two hb
    exact absurd (hin.2 0 (by exact (by decide : tn.adj 0 2))) fun h => by
      have := le_two h; exact absurd this (by decide)⟩

/-- The tip `0` with activity `false` (and its copy `1`). -/
def tipZeroPass : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 0) :=
  ⟨fun _ => false, fun b hin => by
    obtain ⟨b, hb⟩ := b
    rcases le_zero hb with rfl | rfl
    · exact absurd (show Input (G := tn) 0 by unfold Input; decide) hin.1
    · simp [f]⟩

/-- The two tips share no layer, so `(tipTwoPass, tipZeroPass)` is a compatible family. -/
lemma tips_disjoint {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 2)
    (h' : lpt (G := tn) b ≤ lpt (G := tn) 0) : False := by
  obtain rfl := le_two h
  rcases le_zero h' with h | h <;> exact absurd h (by decide)

/-- **The tang is not the limit of its tips.** The compatible family `(tipTwoPass, tipZeroPass)` of
the tips of `3` is not the restriction of any local forward pass at the tang: at the tang, the layer
`2 = 0 ∧ 1` is computed from the other tip, and `true ≠ false ∧ false`. -/
theorem tang_not_limit :
    ¬ ∃ s : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (tang conv_three),
        s.res two_le_tang = tipTwoPass ∧ s.res zero_le_tang = tipZeroPass := by
  rintro ⟨s, e₂, e₀⟩
  have v2 : s.1 ⟨2, two_le_tang⟩ = true :=
    congrArg (fun r : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 2) =>
      r.1 ⟨(2 : Fin 4), le_rfl⟩) e₂
  have v0 : s.1 ⟨0, zero_le_tang⟩ = false :=
    congrArg (fun r : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 0) =>
      r.1 ⟨(0 : Fin 4), le_rfl⟩) e₀
  have hin : Inner (G := tn) (tang conv_three) 2 := by
    refine ⟨fun hi => hi 0 (by decide), fun b' e => ?_⟩
    have k : ∀ b' : Fin 4, tn.adj b' 2 → b' = 0 ∨ b' = 1 := by decide
    rcases k b' e with rfl | rfl
    · exact zero_le_tang
    · exact (lpt_le_pred (G := tn) (by decide) (by decide : tn.adj 0 1)).trans zero_le_tang
  have := s.2 ⟨2, two_le_tang⟩ hin
  rw [v2] at this
  simp [f, v0] at this


/-! ## The tang is strictly smaller than the star -/

/-- The tips of `3` in `tn` are `0` and `2`. -/
lemma tips_three (x : Fin 4) (hx : tn.adj x 3) : x = 0 ∨ x = 2 := by revert x; decide

/-- The compatible family: activity `true` on the tip `2`, `false` on the tip `0`. -/
def tipFamily (i : Tips (G := tn) 3) :
    Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt i.1) := by
  obtain ⟨x, hx⟩ := i
  exact ⟨fun _ => decide (x = 2), fun b hin => by
    rcases tips_three x hx with rfl | rfl
    · obtain ⟨b, hb⟩ := b
      rcases le_zero hb with rfl | rfl
      · exact absurd (show Input (G := tn) 0 by unfold Input; decide) hin.1
      · simp [f]
    · obtain ⟨b, hb⟩ := b
      obtain rfl := le_two hb
      exact absurd (hin.2 0 (by exact (by decide : tn.adj 0 2))) fun h => by
        have := le_two h; exact absurd this (by decide)⟩

lemma tipFamily_two : tipFamily ⟨2, by decide⟩ = tipTwoPass :=
  Subtype.ext (funext fun _ => by simp [tipFamily, tipTwoPass])
lemma tipFamily_zero : tipFamily ⟨0, by decide⟩ = tipZeroPass :=
  Subtype.ext (funext fun _ => by simp [tipFamily, tipZeroPass])

/-- **The tang is strictly smaller than the star**: some section of the activity gavilla at `A★` (a
compatible family of tips) is not the restriction of any section at the tang `A`. -/
theorem tang_to_star_not_surjective :
    ¬ Function.Surjective ((activitySheaf (G := tn) (E := fun _ => Bool) f (fun _ => ())).obj.map
      (homOfLE (star_le_tang conv_three)).op) := by
  intro hsurj
  set S := activitySheaf (G := tn) (E := fun _ => Bool) f (fun _ => ())
  -- lift the family to the gavilla and glue it at the star
  choose σ hσ using fun i : Tips (G := tn) 3 =>
    sheafVal_surjective (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt i.1) (tipFamily i)
  obtain ⟨t, ht, -⟩ := sheaf_star conv_three S σ fun i j Z hi hj => by
    by_cases hij : i = j
    · subst hij; rfl
    · exfalso
      obtain ⟨c, rfl, -⟩ := reach_orig (show Fork.Reach (Fork.orig i.1) Z from hi)
      obtain ⟨x, hx⟩ := i
      obtain ⟨y, hy⟩ := j
      rcases tips_three x hx with rfl | rfl <;> rcases tips_three y hy with rfl | rfl
      · exact hij rfl
      · exact tips_disjoint (show lpt (G := tn) c ≤ lpt (G := tn) 2 from hj) hi
      · exact tips_disjoint (show lpt (G := tn) c ≤ lpt (G := tn) 2 from hi) hj
      · exact hij rfl
  obtain ⟨u, hu⟩ := hsurj t
  -- the local pass at the tang restricts to the family at both tips
  have key : ∀ i : Tips (G := tn) 3,
      (sheafVal (G := tn) (E := fun _ => Bool) f (fun _ => ()) (tang conv_three) u).res
          (tip_le_tang conv_three i.2) =
        tipFamily i := by
    intro i
    rw [← sheafVal_res, ← hσ i, ← ht i, ← hu]
    congr 1
    have hc : homOfLE (show (lpt (G := tn) i.1 : X tn).1 ≤ (tang conv_three).1 from
        tip_le_tang conv_three i.2) =
        tine conv_three i ≫ homOfLE (star_le_tang conv_three) := Subsingleton.elim _ _
    rw [hc, op_comp, Functor.map_comp_apply]
  exact tang_not_limit ⟨sheafVal (G := tn) (E := fun _ => Bool) f (fun _ => ()) (tang conv_three) u,
    (key ⟨2, by decide⟩).trans tipFamily_two, (key ⟨0, by decide⟩).trans tipFamily_zero⟩

end TipNet

end Γ
