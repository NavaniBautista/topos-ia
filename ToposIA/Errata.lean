/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Site

/-!
# Errata of Belfiore–Bennequin §1: imprecisions, and the reading that fixes them

On the residual block `res` (defined below, `0 → 1 → 2 → 3` with the skip connection `1 → 3`;
layer `3` is convergent, with tips `1` and `2`):

* `not_thin`: in the *free* category on `Γ̄` the category `C_X` is not thin, so the site must be
  read as a poset (which is what `ToposIA.Site` does);
* `product_not_functorial`: **on the poset, BB's description of the functioning at a tang (§1.3:
  "over `A★` and `A` we put the product of all the incoming sets", with projections as restrictions)
  is not a presheaf.** The two arrows `A₃ → 1 → 2` and `A₃ → 2` must agree, which forces `proj₂ = f₂
  ∘ proj₁` on the whole product; with `Bool × Bool` and `f₂ = id` this is false
  (`product_not_functorial_bool`). `ToposIA.Functioning` puts at the tang the local forward passes
  on `↓A` instead, which is functorial by construction;
* `not_irreducible`, `not_joined_minimal`: two clauses of Thm 1.2 are false as stated.
-/

open Relation CategoryTheory Opposite

namespace Γ

/-! ## The residual block  0 → 1 → 2 → 3,  1 → 3  (skip connection)

Layer 3 is convergent with tips 1 and 2; the input 0 is not a tip, as the paper recommends. -/

/-- The residual block. -/
abbrev res : Γ := ofEdges 4 [(0, 1), (1, 2), (2, 3), (1, 3)] (by decide)

lemma conv_three : Conv (G := res) 3 := by decide

/-- The input layer `0` of `res`. -/
def x₀ : X res := ⟨.orig 0, by simp⟩
/-- The layer `1` of `res` (a tip of `3`). -/
def x₁ : X res := ⟨.orig 1, by simp⟩
/-- The layer `2` of `res` (a tip of `3`). -/
def x₂ : X res := ⟨.orig 2, by simp⟩
/-- The tang `A₃` of the convergent layer `3`. -/
def A₃ : X res := ⟨.tang 3 conv_three, by simp⟩
/-- The star `A★₃` of the convergent layer `3`. -/
def S₃ : Fork res := .star 3 conv_three

/-- The free quiver of Γ̄ (only used for `not_thin`; local, so it never clashes with the poset). -/
@[reducible] def freeQuiver : Quiver (Fork res) := ⟨fun u v => PLift (Fork.Adj u v)⟩

attribute [local instance] freeQuiver

/-- An edge of Γ̄, checked by `decide`. -/
def edge (u v : Fork res) (h : Fork.Adj u v := by decide) : u ⟶ v := ⟨h⟩

/-- Why C must be read as a poset: in the *free* category on Γ̄, C_X has two different arrows
from the tip `2` to the tang `3` (paths `3 → 3★ → 2` and `3 → 3★ → 1 → 2` in Γ̄), so it would
not be a poset, contrary to Prop. 1.1 (i). -/
theorem not_thin : ¬ Subsingleton (Quiver.Path A₃.1 x₂.1) := fun h => by
  have := congrArg Quiver.Path.length (h.elim
    ((Quiver.Path.nil.cons (edge A₃.1 S₃)).cons (edge S₃ x₂.1))
    (((Quiver.Path.nil.cons (edge A₃.1 S₃)).cons (edge S₃ x₁.1)).cons (edge x₁.1 x₂.1)))
  simp at this

lemma x₂_lt_x₁ : x₂ < x₁ := Fork.lt_of_adj (by decide)
lemma x₁_lt_A₃ : x₁ < A₃ :=
  lt_of_le_of_ne (.head (b := S₃) (by decide) (.single (by decide))) (by simp [x₁, A₃])

/-- Thm 1.2 claims "the tips and the tangs are joined by an irreducible arrow". The tip `2` of
the fork at `3` is not covered by the tang `A₃`: `2 < 1 < A₃`. -/
theorem not_irreducible : Tip (G := res) 2 ∧ ¬ x₂ ⋖ A₃ :=
  ⟨⟨3, by decide, conv_three⟩, fun h => h.2 x₂_lt_x₁ x₁_lt_A₃⟩

/-- Thm 1.2 claims X is made of trees rooted in the maximal points and "joined in the minimal
points". The point `1` lies in the trees of the two maximal points `0` and `A₃`, but it is not
minimal. -/
theorem not_joined_minimal :
    IsMax x₀ ∧ IsMax A₃ ∧ x₀ ≠ A₃ ∧ x₁ ≤ x₀ ∧ x₁ ≤ A₃ ∧ ¬ IsMin x₁ :=
  ⟨input_isMax (by decide) (by decide), tang_isMax, by simp [x₀, A₃],
   (Fork.lt_of_adj (by decide)).le, x₁_lt_A₃.le, fun h => x₂_lt_x₁.not_ge (h x₂_lt_x₁.le)⟩

/-- **BB's product at a tang is not functorial on the poset.** Let `F` be any presheaf on `X res`
whose value at the tang `A₃` is the product `E₁ × E₂` of the values at the tips `1` and `2`, with
the projections as restrictions, and whose restriction from `1` to `2` is a layer map `g`. Then
every pair `(a, b)` satisfies `b = g a`. -/
theorem product_not_functorial {E₁ E₂ : Type} (g : E₁ → E₂) (F : (X res)ᵒᵖ ⥤ Type)
    (eA : F.obj (op A₃) ≃ E₁ × E₂) (e₁ : F.obj (op x₁) ≃ E₁) (e₂ : F.obj (op x₂) ≃ E₂)
    (h₁ : ∀ s, e₁ (F.map (homOfLE x₁_lt_A₃.le).op s) = (eA s).1)
    (h₂ : ∀ s, e₂ (F.map (homOfLE (x₂_lt_x₁.le.trans x₁_lt_A₃.le)).op s) = (eA s).2)
    (h₁₂ : ∀ s, e₂ (F.map (homOfLE x₂_lt_x₁.le).op s) = g (e₁ s)) :
    ∀ p : E₁ × E₂, p.2 = g p.1 := by
  intro p
  have hc : (homOfLE (x₂_lt_x₁.le.trans x₁_lt_A₃.le)) = homOfLE x₂_lt_x₁.le ≫ homOfLE x₁_lt_A₃.le :=
    Subsingleton.elim _ _
  have := h₂ (eA.symm p)
  rw [hc, op_comp, Functor.map_comp_apply, h₁₂, h₁, Equiv.apply_symm_apply] at this
  exact this.symm

/-- … so with `Bool` and the identity layer, no such presheaf exists. -/
theorem product_not_functorial_bool :
    ¬ ∃ (F : (X res)ᵒᵖ ⥤ Type) (eA : F.obj (op A₃) ≃ Bool × Bool) (e₁ : F.obj (op x₁) ≃ Bool)
      (e₂ : F.obj (op x₂) ≃ Bool),
      (∀ s, e₁ (F.map (homOfLE x₁_lt_A₃.le).op s) = (eA s).1) ∧
      (∀ s, e₂ (F.map (homOfLE (x₂_lt_x₁.le.trans x₁_lt_A₃.le)).op s) = (eA s).2) ∧
      (∀ s, e₂ (F.map (homOfLE x₂_lt_x₁.le).op s) = e₁ s) := by
  rintro ⟨F, eA, e₁, e₂, h₁, h₂, h₁₂⟩
  exact absurd (product_not_functorial id F eA e₁ e₂ h₁ h₂ h₁₂ (true, false)) (by decide)

end Γ
