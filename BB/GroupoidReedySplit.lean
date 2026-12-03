/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidSplitPi

/-!
# Theorem 2.3 over the network: Reedy fibrations are split

Over a well-founded poset (the poset of a network is finite), a type `p : E ⟶ B` of diagrams of
groupoids is **Reedy** (`IsDReedy`) if at every point `x`, every arrow `f` of `B(x)` out of `p e`
lifts to an arrow out of `e` that extends any given compatible family of lifts of the restrictions
of `f` at the points `z < x`. This is the right lifting property of the matching map
`E(x) → B(x) ×_{M_x B} M_x E` against the arrows of groupoids, written elementwise.

* `reedySplit`: a Reedy type that is levelwise an isofibration is **split**: the cleavages are
  built by well-founded recursion, each one extending the lifts already chosen below.

With `netML`, the type formers of Theorem 2.3 apply to all Reedy fibrations between diagrams of
groupoids over the poset of a network: `Π` of Reedy types is a type (`reedy_pi_type`) and `J` exists
with its strict computation rule (`reedy_J`).
-/

open CategoryTheory Functor Opposite

namespace GroupoidModel

universe w

variable {P : Type w} [PartialOrder P] {E B : GDiag P} (p : E ⟶ B)

/-- The base arrow `f`, restricted to `z ≤ x` (as in `DSplit`). -/
abbrev resArr {x z : P} (hz : z ≤ x) {e : E.obj (op x)} {b : B.obj (op x)}
    (f : (p.app (op x)).obj e ⟶ b) : (p.app (op z)).obj ((E.res hz).obj e) ⟶ (B.res hz).obj b :=
  eqToHom (Functor.congr_obj (res_nat p hz) e) ≫ (B.res hz).map f

/-- A compatible family of lifts of the restrictions of `f` at the points below `x`. -/
structure LowFam {x : P} (e : E.obj (op x)) {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b) where
  /-- The lift at each `z < x`. -/
  L : ∀ z (hz : z < x), NLift (p.app (op z)) ((E.res hz.le).obj e) (resArr p hz.le f)
  cy : ∀ z z' (hz : z < x) (hz' : z' < z), (E.res hz'.le).obj (L z hz).y = (L z' (hz'.trans hz)).y
  cκ : ∀ z z' (hz : z < x) (hz' : z' < z),
    HEq ((E.res hz'.le).map (L z hz).κ) (L z' (hz'.trans hz)).κ

/-- **Reedy types**: every arrow lifts, extending any compatible family of lifts below. -/
def IsDReedy : Prop :=
  ∀ (x : P) (e : E.obj (op x)) {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b) (F : LowFam p e f),
    ∃ L : NLift (p.app (op x)) e f, ∀ z (hz : z < x),
      (E.res hz.le).obj L.y = (F.L z hz).y ∧ HEq ((E.res hz.le).map L.κ) (F.L z hz).κ

variable {p}

/-- Restricting a restricted arrow is restricting along the composite. -/
lemma resArr_res_heq {x z z' : P} (hz : z ≤ x) (hz' : z' ≤ z) {e : E.obj (op x)} {b : B.obj (op x)}
    (f : (p.app (op x)).obj e ⟶ b) :
    HEq (resArr p hz' (resArr p hz f)) (resArr p (hz'.trans hz) f) :=
  (eqToHom_comp_heq _ _).trans ((heq_map_eqToHom_comp (B.res hz') _ _).trans
    ((res_res_heq B hz hz' f).trans (eqToHom_comp_heq _ _).symm))

/-- The lifts chosen below `x`, applied to the restrictions of `f`. -/
noncomputable abbrev lowOf {x : P} (c : ∀ z, z < x → Cleavage (p.app (op z))) (e : E.obj (op x))
    {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b) (z : P) (hz : z < x) :=
  (c z hz).lift ((E.res hz.le).obj e) (resArr p hz.le f)

/-- Compatibility of the lifts chosen below `x`. -/
def LowCompat {x : P} (c : ∀ z, z < x → Cleavage (p.app (op z))) (e : E.obj (op x))
    {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b) : Prop :=
  (∀ z z' (hz : z < x) (hz' : z' < z),
    (E.res hz'.le).obj (lowOf c e f z hz).y = (lowOf c e f z' (hz'.trans hz)).y) ∧
  (∀ z z' (hz : z < x) (hz' : z' < z),
    HEq ((E.res hz'.le).map (lowOf c e f z hz).κ) (lowOf c e f z' (hz'.trans hz)).κ)

variable (hiso : IsDType p) (hp : IsDReedy p)

open scoped Classical in
/-- One step of the recursion: the identity over identities; otherwise a Reedy lift extending the
lifts chosen below (when they are compatible, which `reedy_compat` shows is always the case). -/
noncomputable def stepLift {x : P} (c : ∀ z, z < x → Cleavage (p.app (op z))) (e : E.obj (op x))
    {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b) : NLift (p.app (op x)) e f :=
  if hf : ∃ he : (p.app (op x)).obj e = b, f = eqToHom he then
    ⟨e, 𝟙 e, by obtain ⟨he, rfl⟩ := hf; exact IsHomLift.id_lift_eqToHom_domain he rfl⟩
  else if hc : LowCompat c e f then
    Classical.choose (hp x e f ⟨lowOf c e f, hc.1, hc.2⟩)
  else nlift (hiso (op x)) e f

lemma stepLift_id {x : P} (c : ∀ z, z < x → Cleavage (p.app (op z))) (e : E.obj (op x))
    {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b)
    (hf : ∃ he : (p.app (op x)).obj e = b, f = eqToHom he) :
    (stepLift hiso hp c e f).y = e ∧ HEq (stepLift hiso hp c e f).κ (𝟙 e) := by
  have hd : stepLift hiso hp c e f = ⟨e, 𝟙 e, by
      obtain ⟨he, rfl⟩ := hf; exact IsHomLift.id_lift_eqToHom_domain he rfl⟩ := by
    unfold stepLift; exact dif_pos hf
  rw [hd]
  exact ⟨rfl, HEq.rfl⟩

lemma stepLift_reedy {x : P} (c : ∀ z, z < x → Cleavage (p.app (op z))) (e : E.obj (op x))
    {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b)
    (hf : ¬ ∃ he : (p.app (op x)).obj e = b, f = eqToHom he) (hc : LowCompat c e f) :
    stepLift hiso hp c e f = Classical.choose (hp x e f ⟨lowOf c e f, hc.1, hc.2⟩) := by
  unfold stepLift
  rw [dif_neg hf, dif_pos hc]

/-- The cleavage at `x` given the cleavages below. -/
noncomputable def stepCl (x : P) (c : ∀ z, z < x → Cleavage (p.app (op z))) :
    Cleavage (p.app (op x)) where
  lift e _ f := stepLift hiso hp c e f
  normal_y e _ f he hf := (stepLift_id hiso hp c e f ⟨he, hf⟩).1
  normal_κ e _ f he hf := (stepLift_id hiso hp c e f ⟨he, hf⟩).2

variable [WellFoundedLT P]

/-- The cleavages, by well-founded recursion. -/
noncomputable def reedyCl : ∀ x : P, Cleavage (p.app (op x)) :=
  (wellFounded_lt (α := P)).fix fun x c => stepCl hiso hp x c

lemma reedyCl_eq (x : P) : reedyCl hiso hp x = stepCl hiso hp x (fun z _ => reedyCl hiso hp z) :=
  (wellFounded_lt (α := P)).fix_eq _ x

/-- **The chosen lifts restrict to the chosen lifts**, strictly below. -/
theorem reedy_compat (x : P) :
    ∀ (e : E.obj (op x)) {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b)
    (z : P) (hz : z < x),
    (E.res hz.le).obj ((reedyCl hiso hp x).lift e f).y =
        ((reedyCl hiso hp z).lift ((E.res hz.le).obj e) (resArr p hz.le f)).y ∧
      HEq ((E.res hz.le).map ((reedyCl hiso hp x).lift e f).κ)
        ((reedyCl hiso hp z).lift ((E.res hz.le).obj e) (resArr p hz.le f)).κ := by
  induction x using WellFoundedLT.induction with
  | _ x IH =>
  intro e b f
  -- the lifts chosen below are compatible, by induction
  have hc : LowCompat (fun z _ => reedyCl hiso hp z) e f := by
    have key : ∀ z z' (hz : z < x) (hz' : z' < z),
        (E.res hz'.le).obj (lowOf (fun z _ => reedyCl hiso hp z) e f z hz).y =
            (lowOf (fun z _ => reedyCl hiso hp z) e f z' (hz'.trans hz)).y ∧
          HEq ((E.res hz'.le).map (lowOf (fun z _ => reedyCl hiso hp z) e f z hz).κ)
            (lowOf (fun z _ => reedyCl hiso hp z) e f z' (hz'.trans hz)).κ := fun z z' hz hz' => by
      have k := IH z hz ((E.res hz.le).obj e) (resArr p hz.le f) z' hz'
      have c := (reedyCl hiso hp z').lift_congr (Functor.congr_obj (E.res_comp hz.le hz'.le) e)
        (Functor.congr_obj (B.res_comp hz.le hz'.le) b) (resArr_res_heq hz.le hz'.le f)
      exact ⟨k.1.trans c.1, k.2.trans c.2⟩
    exact ⟨fun z z' hz hz' => (key z z' hz hz').1, fun z z' hz hz' => (key z z' hz hz').2⟩
  intro z hz
  rw [reedyCl_eq hiso hp x]
  change (E.res hz.le).obj (stepLift hiso hp _ e f).y = _ ∧
      HEq ((E.res hz.le).map (stepLift hiso hp _ e f).κ) _
  by_cases hf : ∃ he : (p.app (op x)).obj e = b, f = eqToHom he
  · obtain ⟨y0, κ0⟩ := stepLift_id hiso hp (fun z _ => reedyCl hiso hp z) e f hf
    obtain ⟨he, rfl⟩ := hf
    have hr : resArr p hz.le (eqToHom he) =
        eqToHom
        ((Functor.congr_obj (res_nat p hz.le) e).trans (congrArg (B.res hz.le).obj he)) := by
      simp [resArr, eqToHom_map]
    have hy := (reedyCl hiso hp z).normal_y _ _ _ hr
    refine ⟨(congrArg (E.res hz.le).obj y0).trans hy.symm, ?_⟩
    exact (heq_map' (E.res hz.le) rfl y0 κ0).trans ((heq_of_eq ((E.res hz.le).map_id e)).trans
      ((reedyCl hiso hp z).normal_κ _ _ _ hr).symm)
  · rw [stepLift_reedy hiso hp _ e f hf hc]
    exact Classical.choose_spec
        (hp x e f ⟨lowOf (fun z _ => reedyCl hiso hp z) e f, hc.1, hc.2⟩) z hz

/-- **Reedy types are split** (on a well-founded poset). -/
noncomputable def reedySplit : DSplit p where
  cl := reedyCl hiso hp
  res_y {x z} h e b f := by
    rcases h.lt_or_eq with hlt | rfl
    · exact (reedy_compat hiso hp x e f z hlt).1
    · have c := (reedyCl hiso hp z).lift_congr (Functor.congr_obj (E.res_refl z) e).symm
        (Functor.congr_obj (B.res_refl z) b).symm
        (((conj_eqToHom_iff_heq _ _ (Functor.congr_obj (B.res_refl z) _)
          (Functor.congr_obj (B.res_refl z) b)).1 (Functor.congr_hom (B.res_refl z) f)).symm.trans
          (eqToHom_comp_heq _ _).symm) (f₂ := resArr p le_rfl f)
      exact (Functor.congr_obj (E.res_refl z) _).trans c.1
  res_κ {x z} h e b f := by
    rcases h.lt_or_eq with hlt | rfl
    · exact (reedy_compat hiso hp x e f z hlt).2
    · have c := (reedyCl hiso hp z).lift_congr (Functor.congr_obj (E.res_refl z) e).symm
        (Functor.congr_obj (B.res_refl z) b).symm
        (((conj_eqToHom_iff_heq _ _ (Functor.congr_obj (B.res_refl z) _)
          (Functor.congr_obj (B.res_refl z) b)).1 (Functor.congr_hom (B.res_refl z) f)).symm.trans
          (eqToHom_comp_heq _ _).symm) (f₂ := resArr p le_rfl f)
      exact ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj (E.res_refl z) e)
        (Functor.congr_obj (E.res_refl z) _)).1 (Functor.congr_hom (E.res_refl z) _)).trans c.2

include hiso hp in
/-- **`Π` of Reedy types is a type** (on a well-founded poset). -/
theorem reedy_pi_type {X : GDiag P} {q : X ⟶ E}
    [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] (hqiso : IsDType q) (hq : IsDReedy q) :
    IsDType (dpiProj p q) :=
  dpiProj_isDType (reedySplit hiso hp) (reedySplit hqiso hq)

omit hiso hp in
/-- **`J` for Reedy types**: a section of any Reedy type over the identity type, with
`J(d) ∘ r = d`. -/
theorem reedy_J {X : GDiag P} {q : X ⟶ vpathDiag p} (hqiso : IsDType q)
    (hq : IsDReedy q) (d : E ⟶ X)
    (hd : d ≫ q = vreflDiag p) :
    ∃ j : vpathDiag p ⟶ X, j ≫ q = 𝟙 _ ∧ vreflDiag p ≫ j = d :=
  ⟨dvJ (reedySplit hqiso hq) d hd, dvJ_section _ d hd, vreflDiag_dvJ _ d hd⟩

end GroupoidModel
