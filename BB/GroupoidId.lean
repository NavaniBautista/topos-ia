/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidPi

/-!
# Belfiore–Bennequin, Theorem 2.3: identity types in context and the eliminator `J`

`GroupoidModel.lean` builds the identity type of a groupoid `A` over the empty
context: `A → A^{0↔1} → A × A`. In a context `B`, a type is an isofibration `p : E ⥤ B` and its
identity type lives over `E ×_B E`; it is the groupoid of *vertical* paths (arrows of `E` over
identities of `B`):

* `VPath p`, with reflexivity `vrefl : E ⥤ VPath p` and endpoints `vendpoints : VPath p ⥤ E ×_B E`;
* `vrefl ⋙ vendpoints` is the diagonal (by `rfl`); `vendpoints` is an isofibration (the identity
  type is a type); `vrefl` is injective on objects and an equivalence (a trivial cofibration);
* **`J`** (`vJ`): for every isofibration `q : X ⥤ VPath p` (a type depending on a path) and every
  `d : E ⥤ X` over `vrefl` (a term over the reflexivity paths) there is a section `vJ` of `q` with
  `vrefl ⋙ vJ = d`: the elimination rule with its computation rule, strictly. The lifts are
  normalized (identities over identities), which is what makes the computation rule strict.

Over the point (`B = 1`) this is the identity type of `GroupoidModel.lean`.
-/

open CategoryTheory Functor

namespace GroupoidModel

universe w

section VPaths

variable {E B : Type w} [Groupoid.{w} E] [Groupoid.{w} B] (p : E ⥤ B)

/-- A vertical path of `p`: an arrow `e₀ ⟶ e₁` of `E` over an identity of `B`. -/
structure VPath where
  /-- The source of the path. -/
  src : E
  /-- The target of the path. -/
  tgt : E
  /-- The arrow of `E`. -/
  path : src ⟶ tgt
  h : p.obj src = p.obj tgt
  vert : p.map path = eqToHom h

variable {p}

/-- A morphism of vertical paths: a commuting square. -/
@[ext] structure VPathHom (x y : VPath p) where
  /-- The arrow between the sources. -/
  s : x.src ⟶ y.src
  /-- The arrow between the targets. -/
  t : x.tgt ⟶ y.tgt
  w : x.path ≫ t = s ≫ y.path

/-- **The vertical paths form a groupoid.** (A single instance, so that every construction over it
uses the same category structure.) -/
noncomputable instance : Groupoid.{w} (VPath p) where
  Hom := VPathHom
  id x := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp u v := ⟨u.s ≫ v.s, u.t ≫ v.t, by
    rw [← Category.assoc, u.w, Category.assoc, v.w, Category.assoc]⟩
  id_comp f := VPathHom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := VPathHom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := VPathHom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
  inv u := ⟨inv u.s, inv u.t, by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← u.w]
    simp⟩
  inv_comp u := VPathHom.ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)
  comp_inv u := VPathHom.ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)

@[ext] lemma VPath.hom_ext {x y : VPath p} {u v : x ⟶ y} (h1 : u.s = v.s) (h2 : u.t = v.t) :
    u = v := VPathHom.ext h1 h2

@[simp] lemma VPath.id_s (x : VPath p) : (𝟙 x : x ⟶ x).s = 𝟙 _ := rfl
@[simp] lemma VPath.id_t (x : VPath p) : (𝟙 x : x ⟶ x).t = 𝟙 _ := rfl
@[simp] lemma VPath.comp_s {x y z : VPath p} (u : x ⟶ y) (v : y ⟶ z) : (u ≫ v).s = u.s ≫ v.s :=
  rfl
@[simp] lemma VPath.comp_t {x y z : VPath p} (u : x ⟶ y) (v : y ⟶ z) : (u ≫ v).t = u.t ≫ v.t :=
  rfl

@[simp] lemma VPath.inv_s {x y : VPath p} (u : x ⟶ y) : (inv u).s = inv u.s := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← VPath.comp_s, IsIso.hom_inv_id, VPath.id_s]

@[simp] lemma VPath.inv_t {x y : VPath p} (u : x ⟶ y) : (inv u).t = inv u.t := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← VPath.comp_t, IsIso.hom_inv_id, VPath.id_t]

variable (p)

/-- Reflexivity `r : E ⥤ VPath p`, `e ↦ 𝟙 e`. -/
abbrev vrefl : E ⥤ VPath p where
  obj e := ⟨e, e, 𝟙 e, rfl, by simp⟩
  map f := ⟨f, f, by simp⟩

/-- The source of a vertical path: a retraction of `vrefl`. -/
abbrev vsrc : VPath p ⥤ E where
  obj x := x.src
  map u := u.s

/-- The diagonal `E ⥤ E ×_B E`. -/
def vdiag : E ⥤ Pb p p := pbLift (𝟭 E) (𝟭 E) rfl

/-- The endpoints `Id : VPath p ⥤ E ×_B E`. -/
def vendpoints : VPath p ⥤ Pb p p where
  obj x := ⟨x.src, x.tgt, x.h⟩
  map {x y} u := ⟨u.s, u.t, by
    have := congrArg p.map u.w
    simp only [Functor.map_comp, x.vert, y.vert] at this
    exact this.symm⟩

/-- **`Id ∘ r = Δ`** in context. -/
theorem vendpoints_vrefl : vrefl p ⋙ vendpoints p = vdiag p := rfl

theorem vrefl_vsrc : vrefl p ⋙ vsrc p = 𝟭 E := rfl

/-- **The identity type in context is a type**: the endpoints map is an isofibration. -/
theorem vendpoints_isIsofibration : IsIsofibration (vendpoints p) := by
  rintro x ⟨a, e, h⟩ ⟨f₁, f₂, hw⟩
  dsimp only [vendpoints] at f₁ f₂ hw
  refine ⟨⟨a, e, inv f₁ ≫ x.path ≫ f₂, h, ?_⟩, ⟨f₁, f₂, ?_⟩, rfl, ?_⟩
  · simp only [Functor.map_comp, Functor.map_inv, x.vert]
    rw [← hw, IsIso.inv_hom_id_assoc]
  · simp
  · exact Category.comp_id _

/-- `vrefl` is injective on objects: a cofibration. -/
theorem vrefl_injective : Function.Injective (vrefl p).obj := fun _ _ h => congrArg VPath.src h

/-- The canonical arrow `vrefl (vsrc x) ⟶ x`: the identity on the reflexivity paths. -/
def vcontr (x : VPath p) : (vrefl p).obj x.src ⟶ x :=
  ⟨𝟙 _, x.path, by simp [vrefl]⟩

theorem vcontr_vrefl (e : E) : vcontr p ((vrefl p).obj e) = 𝟙 _ := rfl

/-- `vrefl` is an equivalence, with inverse the source map: so `vrefl` is a trivial cofibration. -/
noncomputable def vreflEquiv : E ≌ VPath p :=
  CategoryTheory.Equivalence.mk (vrefl p) (vsrc p) (Iso.refl _)
    (NatIso.ofComponents (fun x => asIso (vcontr p x))
      (fun {x y} u => by
        ext
        · simp [vcontr, vrefl]
        · simp [vcontr, vrefl, u.w]))

end VPaths

/-! ## Normalized lifts -/

section NLift

variable {X E : Type w} [Groupoid.{w} X] [Groupoid.{w} E] {q : X ⥤ E}

/-- A lift along `q` of an arrow `f` out of `q x`. -/
structure NLift (q : X ⥤ E) (x : X) {e : E} (f : q.obj x ⟶ e) where
  /-- The target of the lift. -/
  y : X
  /-- The lifted arrow. -/
  κ : x ⟶ y
  lies : q.IsHomLift f κ

open scoped Classical in
/-- A **normalized** lift: the identity when `f` is an `eqToHom`, a chosen lift otherwise. -/
noncomputable def nlift (hq : IsIsofibration q) (x : X) {e : E} (f : q.obj x ⟶ e) : NLift q x f :=
  if hf : ∃ he : q.obj x = e, f = eqToHom he then
    ⟨x, 𝟙 x, by
      obtain ⟨he, rfl⟩ := hf
      exact IsHomLift.id_lift_eqToHom_domain he rfl⟩
  else
    ⟨(hq x f).choose, (hq x f).choose_spec.choose, by
      obtain ⟨h, hφ⟩ := (hq x f).choose_spec.choose_spec
      exact IsHomLift.of_commsq q f _ rfl h (by simpa using hφ)⟩

lemma nlift_eq (hq : IsIsofibration q) (x : X) {e : E} (f : q.obj x ⟶ e) (he : q.obj x = e)
    (hf : f = eqToHom he) : (nlift hq x f).y = x := by
  unfold nlift
  rw [dif_pos ⟨he, hf⟩]

lemma nlift_κ_heq (hq : IsIsofibration q) (x : X) {e : E} (f : q.obj x ⟶ e) (he : q.obj x = e)
    (hf : f = eqToHom he) : HEq (nlift hq x f).κ (𝟙 x) := by
  unfold nlift
  rw [dif_pos ⟨he, hf⟩]

omit [Groupoid E] in
lemma eqToHom_of_heq {x y : X} (h : x = y) (κ : x ⟶ y) (hκ : HEq κ (𝟙 x)) : κ = eqToHom h := by
  subst h
  exact eq_of_heq hκ

/-- A functor `F` with `q (F a) = H a` whose arrows lift those of `H` satisfies `F ⋙ q = H`. -/
lemma functor_ext_of_isHomLift {A : Type w} [Groupoid.{w} A] (F : A ⥤ X) (H : A ⥤ E)
    (hobj : ∀ a, q.obj (F.obj a) = H.obj a)
    (hmap : ∀ {a a'} (f : a ⟶ a'), q.IsHomLift (H.map f) (F.map f)) : F ⋙ q = H :=
  CategoryTheory.Functor.ext hobj (fun _ _ f => by
    have := hmap f
    exact IsHomLift.fac' q (H.map f) (F.map f))

end NLift

/-! ## The eliminator `J` -/

section Elim

variable {E B X : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] {p : E ⥤ B}

/-- Conjugating `vrefl (u.s)` by the canonical arrows gives back `u`. -/
lemma vcontr_conj {x y : VPath p} (u : x ⟶ y) :
    inv (vcontr p x) ≫ (vrefl p).map u.s ≫ vcontr p y = u := by
  ext
  · simp [vcontr, vrefl]
  · simp only [VPath.comp_t, VPath.inv_t]
    change inv x.path ≫ u.s ≫ y.path = u.t
    rw [← u.w, IsIso.inv_hom_id_assoc]

variable {q : X ⥤ VPath p} (hq : IsIsofibration q) (d : E ⥤ X) (hd : d ⋙ q = vrefl p)

include hd in
lemma d_obj (e : E) : q.obj (d.obj e) = (vrefl p).obj e := Functor.congr_obj hd e

/-- The normalized lift of `vcontr x` out of `d (src x)`. -/
noncomputable def jLift (x : VPath p) :=
  nlift hq (d.obj x.src) (eqToHom (d_obj d hd x.src) ≫ vcontr p x)

/-- **The eliminator `J`**: from a term `d` over the reflexivity paths, a section of `q`. -/
noncomputable def vJ : VPath p ⥤ X where
  obj x := (jLift hq d hd x).y
  map {x y} u := inv (jLift hq d hd x).κ ≫ d.map u.s ≫ (jLift hq d hd y).κ
  map_id x := by simp
  map_comp {x y z} u v := by simp

theorem vJ_isHomLift {x y : VPath p} (u : x ⟶ y) : q.IsHomLift u ((vJ hq d hd).map u) := by
  change q.IsHomLift u (inv (jLift hq d hd x).κ ≫ d.map u.s ≫ (jLift hq d hd y).κ)
  have := (jLift hq d hd x).lies
  have := (jLift hq d hd y).lies
  have hc : q.map (d.map u.s) =
      eqToHom (d_obj d hd x.src) ≫ (vrefl p).map u.s ≫ eqToHom (d_obj d hd y.src).symm := by
    have := Functor.congr_hom hd u.s
    rwa [Functor.comp_map] at this
  exact isHomLift_of_eq q (f := inv (eqToHom (d_obj d hd x.src) ≫ vcontr p x) ≫
      q.map (d.map u.s) ≫ (eqToHom (d_obj d hd y.src) ≫ vcontr p y)) (by
    rw [hc]
    simp only [IsIso.inv_comp, inv_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    exact vcontr_conj u) _

/-- `J(d)` is a section of the type `q`. -/
theorem vJ_section : vJ hq d hd ⋙ q = 𝟭 (VPath p) :=
  functor_ext_of_isHomLift _ _
    (fun x => @IsHomLift.codomain_eq _ _ _ _ q _ _ _ _ _ _ (jLift hq d hd x).lies)
    (fun u => vJ_isHomLift hq d hd u)

/-- **Computation rule** `J(d)(refl e) = d(e)`, strictly: `vrefl ⋙ J(d) = d`. -/
theorem vrefl_vJ : vrefl p ⋙ vJ hq d hd = d := by
  have hf : ∀ e, eqToHom (d_obj d hd e) ≫ vcontr p ((vrefl p).obj e) = eqToHom (d_obj d hd e) :=
    fun e => Category.comp_id _
  have hobj : ∀ e, (vJ hq d hd).obj ((vrefl p).obj e) = d.obj e := fun e =>
    nlift_eq hq _ _ (d_obj d hd e) (hf e)
  refine CategoryTheory.Functor.ext hobj (fun e e' f => ?_)
  change inv (jLift hq d hd ((vrefl p).obj e)).κ ≫ d.map f ≫
      (jLift hq d hd ((vrefl p).obj e')).κ = _
  rw [eqToHom_of_heq (hobj e).symm (jLift hq d hd ((vrefl p).obj e)).κ
      (nlift_κ_heq hq _ _ (d_obj d hd e) (hf e)),
    eqToHom_of_heq (hobj e').symm (jLift hq d hd ((vrefl p).obj e')).κ
      (nlift_κ_heq hq _ _ (d_obj d hd e') (hf e'))]
  erw [inv_eqToHom]
  rfl

end Elim

end GroupoidModel
