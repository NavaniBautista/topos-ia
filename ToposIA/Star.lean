/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Gluing
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Set

/-!
# The activity gavilla at `A★`: the limit over the tips, made explicit

`ToposIA.Functioning` extends the functioning presheaf `X^w` (on `X`, without the stars) to a
gavilla `S` on the site `(C, J)` through the abstract equivalence `cor_1`. Here its value at a star
`A★` is computed:

* `tipSieve_mem`: the tines `a' → A★` generate a covering sieve of `J`;
* `sheaf_star`: **for any gavilla on `(C, J)`, a section at `A★` is the same as a compatible family
  of sections at the tips** (unique gluing), compatibility meaning agreement below any two tips.
  This is the sheaf condition for the only non-trivial covering of `J`, written out;
* `sheafVal`, `sheafVal_res`: the values of the activity gavilla at the points of `X` are the local
  forward passes, compatibly with restriction;
* `tang_to_star_injective`: the restriction `S(A) → S(A★)` from the tang to the star is
  **injective** (a local pass at the tang is determined by the tips, `Loc.ext_tang`);
* and **not surjective** in general: on the network `tn` some section at `A★`, a compatible family
  of tips, is not the restriction of any section at the tang (`TipNet.tang_to_star_not_surjective`,
  in `ToposIA.Examples.TipNet`).

So BB's `A★` is the bare limit over the tips, and the tang `A` is that limit cut down by the layer
equations among the tips: the fork separates the two, and the gavilla sees both.
-/

open CategoryTheory Opposite Presieve

namespace Γ

section General

variable {G : Γ} {a : G.V} (h : Conv a)

/-- The tips of `a`. -/
abbrev Tips (a : G.V) := {x : G.V // G.adj x a}

/-- The tine `a' → A★` of a tip. -/
def tine (x : Tips a) : (Fork.orig x.1 : Fork G) ⟶ Fork.star a h := homOfLE (tine_le h x.2)

/-- The tines generate a covering sieve of `J` at `A★`. -/
lemma tipSieve_mem :
    Sieve.generate (ofArrows (fun x : Tips a => (Fork.orig x.1 : Fork G)) (tine h)) ∈
      J G (.star a h) := by
  have : Cov (Fork.star a h)
      (Sieve.generate (ofArrows (fun x : Tips a => (Fork.orig x.1 : Fork G)) (tine h))) :=
    fun x e => ⟨_, 𝟙 _, _, ofArrows.mk (⟨x, e⟩ : Tips a), Category.id_comp _⟩
  exact this

/-- **The sheaf condition at `A★`, explicitly.** For a gavilla `F` on `(C, J)`, every family of
sections at the tips that agrees below any two tips glues to a unique section at `A★`. -/
theorem sheaf_star (F : Sheaf (J G) (Type)) (s : ∀ i : Tips a, F.obj.obj (op (Fork.orig i.1)))
    (hs : ∀ (i j : Tips a) (Z : Fork G) (hi : Z ≤ .orig i.1) (hj : Z ≤ .orig j.1),
      F.obj.map (homOfLE hi).op (s i) = F.obj.map (homOfLE hj).op (s j)) :
    ∃! t, ∀ i, F.obj.map (tine h i).op t = s i := by
  have hF := (isSheaf_iff_isSheaf_of_type (J G) F.obj).1 F.property _ (tipSieve_mem h)
  rw [← isSheafFor_iff_generate] at hF
  refine (isSheafFor_arrows_iff _ _).1 hF s fun i j Z gi gj _ => ?_
  rw [Subsingleton.elim gi (homOfLE gi.le), Subsingleton.elim gj (homOfLE gj.le)]
  exact hs i j Z gi.le gj.le

/-- … and two sections at `A★` that agree at every tip are equal. -/
theorem sheaf_star_ext (F : Sheaf (J G) (Type)) {t t' : F.obj.obj (op (Fork.star a h))}
    (ht : ∀ i, F.obj.map (tine h i).op t = F.obj.map (tine h i).op t') : t = t' := by
  obtain ⟨u, -, hu⟩ := sheaf_star h F (fun i => F.obj.map (tine h i).op t') fun i j Z hi hj => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    congr 2
  exact (hu t ht).trans (hu t' fun _ => rfl).symm

end General

/-! ## The activity gavilla -/

section Activity

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b)

/-- The value of the activity gavilla at a point of `X` is the set of local forward passes. -/
noncomputable def sheafVal (y : X G) : (activitySheaf f w).obj.obj (op y.1) → Loc f w y :=
  fun s => (activitySheafRestrict (f := f) (w := w)).hom.app (op y) s

lemma sheafVal_injective (y : X G) : Function.Injective (sheafVal f w y) :=
  ((activitySheafRestrict (f := f) (w := w)).app (op y)).toEquiv.injective

lemma sheafVal_surjective (y : X G) : Function.Surjective (sheafVal f w y) :=
  ((activitySheafRestrict (f := f) (w := w)).app (op y)).toEquiv.surjective

/-- `sheafVal` commutes with restriction. -/
lemma sheafVal_res {x y : X G} (hxy : x ≤ y) (s : (activitySheaf f w).obj.obj (op y.1)) :
    sheafVal f w x ((activitySheaf f w).obj.map (homOfLE (show x.1 ≤ y.1 from hxy)).op s) =
      (sheafVal f w y s).res hxy := by
  exact NatTrans.naturality_apply (activitySheafRestrict (f := f) (w := w)).hom (homOfLE hxy).op s

lemma star_le_tang {a : G.V} (h : Conv a) : (Fork.star a h : Fork G) ≤ .tang a h := .single rfl

/-- **The restriction from the tang to the star is injective.** -/
theorem tang_to_star_injective {a : G.V} (h : Conv a) :
    Function.Injective ((activitySheaf f w).obj.map (homOfLE (star_le_tang h)).op) := by
  intro s s' e
  apply sheafVal_injective f w (tang h)
  refine Loc.ext_tang f w h fun x ex => ?_
  rw [← sheafVal_res, ← sheafVal_res]
  congr 1
  have hc : homOfLE (show (lpt x : X G).1 ≤ (tang h).1 from tip_le_tang h ex) =
      tine h ⟨x, ex⟩ ≫ homOfLE (star_le_tang h) := Subsingleton.elim _ _
  rw [hc, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, e]

end Activity

end Γ
