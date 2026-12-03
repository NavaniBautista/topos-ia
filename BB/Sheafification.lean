/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Errata

/-!
# Belfiore–Bennequin §1.3: the product at the star `A★` and the sheafification

§1.3 (pp. 11–12) puts at `A★` "the product of all the incoming sets", and describes the sheafification
of a presheaf `X` over `(C, J)` as replacing `X_{A★}` by the product of the `X_{a'}`; in particular "the sheaf
`C★` associated to a constant presheaf `C` replaces `C` in `A★` by a product `Cⁿ`". On the poset `C` of the
residual block `res` (`ToposIA.Errata`) both readings fail:

* `product_forces_subsingleton`, `res_product_false`: a presheaf with `X(A★) = X₁ × X₂` and the projections
  as restrictions forces `X₂` to be a subsingleton as soon as `X₁` is inhabited, because the arrow
  `2 ≤ 1` composes with `1 ≤ A★`;
* `res_sheafification_false`: hence there is no such `C★` for `C = Bool`.

The core treats the same problem at the tang `A` of the poset `X` (`Γ.product_not_functorial`).
-/

open CategoryTheory Opposite

namespace Γ

/-- In a presheaf on a preorder, if the value at `s` is the product of the values at `b` and `a`
(restrictions = projections) while `a ≤ b ≤ s`, then the value at `a` is a subsingleton. -/
theorem product_forces_subsingleton {P : Type*} [Preorder P] (F : Pᵒᵖ ⥤ Type*) {a b s : P}
    (hab : a ≤ b) (hbs : b ≤ s) (has : a ≤ s) (e : F.obj (op s) ≃ F.obj (op b) × F.obj (op a))
    (hb : ∀ x, F.map (homOfLE hbs).op x = (e x).1) (ha : ∀ x, F.map (homOfLE has).op x = (e x).2)
    [Nonempty (F.obj (op b))] : Subsingleton (F.obj (op a)) := by
  obtain ⟨y⟩ := ‹Nonempty (F.obj (op b))›
  have key : ∀ t, t = F.map (homOfLE hab).op y := fun t => by
    have h := ha (e.symm (y, t))
    rw [show homOfLE has = homOfLE hab ≫ homOfLE hbs from rfl, op_comp, F.map_comp,
      types_comp_apply, hb, e.apply_symm_apply] at h
    exact h.symm
  exact ⟨fun u v => (key u).trans (key v).symm⟩

lemma res_two_le_one : (.orig 2 : Fork res) ≤ .orig 1 := .single (by decide)
lemma res_one_le_star : (.orig 1 : Fork res) ≤ S₃ := tine_le conv_three (by decide)
lemma res_two_le_star : (.orig 2 : Fork res) ≤ S₃ := tine_le conv_three (by decide)

/-- **Erratum (§1.3)**: on the poset `C` of the residual block, no presheaf has
`X(A★) = X₁ × X₂` with the projections as restrictions unless `X₂` is a subsingleton (`X₁ ≠ ∅`).
Hence neither "`X^w` with `X_{A★} = ∏ X_{a'}`" nor "`C★(A★) = C²`" (for `C` with two elements) exists.
-/
theorem res_product_false (F : (Fork res)ᵒᵖ ⥤ Type*)
    (e : F.obj (op S₃) ≃ F.obj (op (.orig 1)) × F.obj (op (.orig 2)))
    (h₁ : ∀ x, F.map (homOfLE res_one_le_star).op x = (e x).1)
    (h₂ : ∀ x, F.map (homOfLE res_two_le_star).op x = (e x).2)
    [Nonempty (F.obj (op (.orig 1)))] : Subsingleton (F.obj (op (.orig 2))) :=
  product_forces_subsingleton F res_two_le_one res_one_le_star res_two_le_star e h₁ h₂

/-- The paper's sheafification of the constant presheaf `C = Bool` (`C★(A★) = C²`, restrictions the
projections, `C★` unchanged at the layers) does not exist on the residual block. -/
theorem res_sheafification_false (F : (Fork res)ᵒᵖ ⥤ Type)
    (e : F.obj (op S₃) ≃ F.obj (op (.orig 1)) × F.obj (op (.orig 2)))
    (h₁ : ∀ x, F.map (homOfLE res_one_le_star).op x = (e x).1)
    (h₂ : ∀ x, F.map (homOfLE res_two_le_star).op x = (e x).2)
    (c₁ : F.obj (op (.orig 1)) ≃ Bool) (c₂ : F.obj (op (.orig 2)) ≃ Bool) : False := by
  have : Nonempty (F.obj (op (.orig 1))) := ⟨c₁.symm true⟩
  have := res_product_false F e h₁ h₂
  exact absurd (c₂.symm.injective (Subsingleton.elim (c₂.symm true) (c₂.symm false))) (by decide)

end Γ
