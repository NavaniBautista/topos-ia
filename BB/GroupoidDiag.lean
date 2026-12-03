/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidId

/-!
# Theorem 2.3 over the poset of a network: diagrams of groupoids

The paper's Thm 2.3 is about stacks over the poset `C` of a network. For groupoids these are the
presheaves of groupoids `Cᵒᵖ ⥤ Grpd` (on the Alexandrov site of a poset every presheaf is a sheaf,
and each point has a smallest neighbourhood, so descent is trivial). A context is such a diagram,
and a type over a context `B` is a natural transformation `p : E ⟶ B` whose components are
isofibrations (`IsDType`). This file lifts to diagrams the part of the structure of
`GroupoidML.lean` that is computed level by level:

* `Σ`: types contain the identities and compose;
* substitution: the levelwise strict pullback is a diagram (`pbDiag`), strictly functorial, with the
  universal property of the pullback of diagrams (`pbDiagLift`, by `rfl`), and its projection is a
  type;
* identity types: the levelwise vertical paths form a diagram (`vpathDiag`), with natural
  reflexivity and endpoints; `Id ∘ r = Δ`, the endpoints are a type and reflexivity is levelwise a
  trivial cofibration.

`Π` and `J` are not levelwise: their constructions use chosen lifts, which must be compatible with
the restriction functors. This needs the Reedy condition on the types (Shulman 2015, for inverse
diagrams such as the presheaves on a finite poset): `GroupoidDiagPi.lean` and `GroupoidSplit.lean`.
-/

open CategoryTheory Functor Opposite

namespace GroupoidModel

universe w

variable {P : Type w} [Preorder P]

/-- Diagrams of groupoids over `P`: presheaves of groupoids. -/
abbrev GDiag (P : Type w) [Preorder P] := Pᵒᵖ ⥤ Grpd.{w, w}

/-- A type over the diagram `B`: a natural transformation with isofibrations as components. -/
def IsDType {E B : GDiag P} (p : E ⟶ B) : Prop := ∀ x, IsIsofibration (p.app x)

/-- The identities are types. -/
theorem isDType_id (E : GDiag P) : IsDType (𝟙 E) := fun _ => isIsofibration_id

/-- **`Σ` over the network**: types compose. -/
theorem IsDType.comp {E B C : GDiag P} {p : E ⟶ B} {q : B ⟶ C} (hp : IsDType p) (hq : IsDType q) :
    IsDType (p ≫ q) := fun x => (hp x).comp (hq x)

/-! ## Substitution: the strict pullback of diagrams -/

section Pullback

variable {E B A : GDiag P} (p : E ⟶ B) (f : A ⟶ B)

/-- The restriction functors of the levelwise pullback. -/
noncomputable def pbRes {x y : Pᵒᵖ} (h : x ⟶ y) : Pb (p.app x) (f.app x) ⥤ Pb (p.app y) (f.app y) :=
  pbLift (pbFst ⋙ A.map h) (pbSnd ⋙ E.map h) (by
    have hf : A.map h ⋙ f.app y = f.app x ⋙ B.map h := f.naturality h
    have hp : E.map h ⋙ p.app y = p.app x ⋙ B.map h := p.naturality h
    rw [Functor.assoc, hf, ← Functor.assoc, pb_comm, Functor.assoc, ← hp, ← Functor.assoc])

/-- **Substitution in diagrams**: the levelwise strict pullback, a diagram of groupoids. -/
noncomputable def pbDiag : GDiag P where
  obj x := Grpd.of (Pb (p.app x) (f.app x))
  map h := pbRes p f h
  map_id x := (pbLift_unique _ _ _ (𝟭 _) (by rw [A.map_id]; rfl) (by rw [E.map_id]; rfl)).symm
  map_comp {x y z} h h' := (pbLift_unique _ _ _ (pbRes p f h ⋙ pbRes p f h')
    (by rw [A.map_comp]; rfl) (by rw [E.map_comp]; rfl)).symm

/-- The first projection, the substituted type. -/
noncomputable def pbDiagFst : pbDiag p f ⟶ A where
  app _ := pbFst
  naturality _ _ _ := rfl

/-- The second projection. -/
noncomputable def pbDiagSnd : pbDiag p f ⟶ E where
  app _ := pbSnd
  naturality _ _ _ := rfl

/-- The pullback square of diagrams commutes. -/
theorem pbDiag_comm : pbDiagFst p f ≫ f = pbDiagSnd p f ≫ p :=
  NatTrans.ext (funext fun x => pb_comm (p := p.app x) (f := f.app x))

/-- **Substitution preserves types** over the network. -/
theorem IsDType.pullback {p : E ⟶ B} (hp : IsDType p) : IsDType (pbDiagFst p f) :=
  fun x => IsIsofibration.pullback (f := f.app x) (hp x)

variable {p f}

/-- The universal property of the pullback of diagrams (existence). -/
noncomputable def pbDiagLift {T : GDiag P} (g : T ⟶ A) (k : T ⟶ E) (w : g ≫ f = k ≫ p) :
    T ⟶ pbDiag p f where
  app x := pbLift (g.app x) (k.app x) (congrArg (fun t => NatTrans.app t x) w)
  naturality {x y} h := by
    have wy : (T.map h ⋙ g.app y) ⋙ f.app y = (T.map h ⋙ k.app y) ⋙ p.app y := by
      rw [Functor.assoc, Functor.assoc,
        show g.app y ⋙ f.app y = k.app y ⋙ p.app y from congrArg (fun t => NatTrans.app t y) w]
    refine (pbLift_unique _ _ wy _ ?_ ?_).trans (pbLift_unique _ _ wy _ ?_ ?_).symm
    · rfl
    · rfl
    · change g.app x ⋙ A.map h = T.map h ⋙ g.app y
      exact (g.naturality h).symm
    · change k.app x ⋙ E.map h = T.map h ⋙ k.app y
      exact (k.naturality h).symm

theorem pbDiagLift_fst {T : GDiag P} (g : T ⟶ A) (k : T ⟶ E) (w : g ≫ f = k ≫ p) :
    pbDiagLift g k w ≫ pbDiagFst p f = g := rfl

theorem pbDiagLift_snd {T : GDiag P} (g : T ⟶ A) (k : T ⟶ E) (w : g ≫ f = k ≫ p) :
    pbDiagLift g k w ≫ pbDiagSnd p f = k := rfl

/-- The universal property of the pullback of diagrams (uniqueness). -/
theorem pbDiagLift_unique {T : GDiag P} (g : T ⟶ A) (k : T ⟶ E) (w : g ≫ f = k ≫ p)
    (L : T ⟶ pbDiag p f) (h1 : L ≫ pbDiagFst p f = g) (h2 : L ≫ pbDiagSnd p f = k) :
    L = pbDiagLift g k w := by
  subst h1 h2
  rfl

end Pullback

/-! ## Identity types: the diagram of vertical paths -/

section VPathDiag

variable {E B E' B' E'' B'' : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} E']
  [Groupoid.{w} B'] [Groupoid.{w} E''] [Groupoid.{w} B''] {p : E ⥤ B} {p' : E' ⥤ B'}
  {p'' : E'' ⥤ B''}

lemma vpathMap_h (F : E ⥤ E') (G : B ⥤ B') (w : p ⋙ G = F ⋙ p') (x : VPath p) :
    p'.obj (F.obj x.src) = p'.obj (F.obj x.tgt) :=
  (Functor.congr_obj w x.src).symm.trans ((congrArg G.obj x.h).trans (Functor.congr_obj w x.tgt))

/-- A commuting square `p ⋙ G = F ⋙ p'` maps vertical paths to vertical paths. -/
def vpathMap (F : E ⥤ E') (G : B ⥤ B') (w : p ⋙ G = F ⋙ p') : VPath p ⥤ VPath p' where
  obj x := ⟨F.obj x.src, F.obj x.tgt, F.map x.path, vpathMap_h F G w x, by
    have := Functor.congr_hom w.symm x.path
    simp only [Functor.comp_map, x.vert, eqToHom_map] at this
    rw [this]
    simp⟩
  map u := ⟨F.map u.s, F.map u.t, by rw [← F.map_comp, ← F.map_comp, u.w]⟩
  map_id x := by ext <;> simp
  map_comp u v := by ext <;> simp

@[simp] lemma vpathMap_obj_src (F : E ⥤ E') (G : B ⥤ B') (w : p ⋙ G = F ⋙ p') (x : VPath p) :
    ((vpathMap F G w).obj x).src = F.obj x.src := rfl
@[simp] lemma vpathMap_obj_tgt (F : E ⥤ E') (G : B ⥤ B') (w : p ⋙ G = F ⋙ p') (x : VPath p) :
    ((vpathMap F G w).obj x).tgt = F.obj x.tgt := rfl
@[simp] lemma vpathMap_map_s (F : E ⥤ E') (G : B ⥤ B') (w : p ⋙ G = F ⋙ p') {x y : VPath p}
    (u : x ⟶ y) : ((vpathMap F G w).map u).s = F.map u.s := rfl
@[simp] lemma vpathMap_map_t (F : E ⥤ E') (G : B ⥤ B') (w : p ⋙ G = F ⋙ p') {x y : VPath p}
    (u : x ⟶ y) : ((vpathMap F G w).map u).t = F.map u.t := rfl

omit [Groupoid E'] [Groupoid B'] in
/-- Two vertical paths with the same endpoints and equal arrows are equal. -/
lemma VPath.mk_eq (a b : E) {f f' : a ⟶ b} (hf : f = f') (h h' : p.obj a = p.obj b) (v v') :
    (⟨a, b, f, h, v⟩ : VPath p) = ⟨a, b, f', h', v'⟩ := by
  subst hf
  rfl

omit [Groupoid E'] [Groupoid B'] in
lemma VPath.eqToHom_s {x y : VPath p} (h : x = y) :
    (eqToHom h).s = eqToHom (congrArg VPath.src h) := by
  subst h
  rfl

omit [Groupoid E'] [Groupoid B'] in
lemma VPath.eqToHom_t {x y : VPath p} (h : x = y) :
    (eqToHom h).t = eqToHom (congrArg VPath.tgt h) := by
  subst h
  rfl

lemma vpathMap_id_of_eq {F : E ⥤ E} {G : B ⥤ B} (w : p ⋙ G = F ⋙ p) (hF : F = 𝟭 E)
    (hG : G = 𝟭 B) : vpathMap F G w = 𝟭 (VPath p) := by
  subst hF hG
  rfl

lemma vpathMap_comp_of_eq {F : E ⥤ E''} {G : B ⥤ B''} (w : p ⋙ G = F ⋙ p'')
    (F₁ : E ⥤ E') (G₁ : B ⥤ B') (w₁ : p ⋙ G₁ = F₁ ⋙ p') (F₂ : E' ⥤ E'') (G₂ : B' ⥤ B'')
    (w₂ : p' ⋙ G₂ = F₂ ⋙ p'') (hF : F = F₁ ⋙ F₂) (hG : G = G₁ ⋙ G₂) :
    vpathMap F G w = vpathMap F₁ G₁ w₁ ⋙ vpathMap F₂ G₂ w₂ := by
  subst hF hG
  rfl

end VPathDiag

section IdDiag

variable {E B : GDiag P} (p : E ⟶ B)

/-- **Identity types over the network**: the diagram of vertical paths. -/
noncomputable def vpathDiag : GDiag P where
  obj x := Grpd.of (VPath (p.app x))
  map h := vpathMap (E.map h) (B.map h) (p.naturality h).symm
  map_id x := vpathMap_id_of_eq _ (E.map_id x) (B.map_id x)
  map_comp h h' := vpathMap_comp_of_eq _ _ _ (p.naturality h).symm _ _ (p.naturality h').symm
    (E.map_comp h h') (B.map_comp h h')

/-- Reflexivity, natural in the restrictions. -/
noncomputable def vreflDiag : E ⟶ vpathDiag p where
  app x := vrefl (p.app x)
  naturality {x y} h := by
    change E.map h ⋙ vrefl (p.app y) =
        vrefl (p.app x) ⋙ vpathMap (E.map h) (B.map h) (p.naturality h).symm
    refine CategoryTheory.Functor.ext (fun e => VPath.mk_eq _ _ ((E.map h).map_id e).symm _ _ _ _)
      (fun e e' u => ?_)
    apply VPath.hom_ext
    · simp only [comp_obj, Functor.comp_map, VPath.comp_s, vpathMap_obj_src, vpathMap_map_s,
        VPath.eqToHom_s, eqToHom_naturality, eqToHom_refl, Category.id_comp]
      erw [VPath.eqToHom_s, eqToHom_refl, Category.id_comp]
    · simp only [comp_obj, Functor.comp_map, VPath.comp_t, vpathMap_obj_tgt, vpathMap_map_t,
        VPath.eqToHom_t, eqToHom_naturality, eqToHom_refl, Category.id_comp]
      erw [VPath.eqToHom_t, eqToHom_refl, Category.id_comp]

/-- The endpoints, a natural transformation to the substitution `E ×_B E`. -/
noncomputable def vendpointsDiag : vpathDiag p ⟶ pbDiag p p where
  app x := vendpoints (p.app x)
  naturality _ _ _ := rfl

/-- **`Id ∘ r = Δ` over the network**: reflexivity followed by the endpoints is the diagonal. -/
theorem vreflDiag_vendpointsDiag :
    vreflDiag p ≫ vendpointsDiag p = pbDiagLift (𝟙 E) (𝟙 E) rfl :=
  NatTrans.ext (funext fun _ => rfl)

/-- **The identity type over the network is a type**. -/
theorem vendpointsDiag_isDType : IsDType (vendpointsDiag p) :=
  fun x => vendpoints_isIsofibration (p.app x)

/-- Reflexivity, levelwise: injective on objects and an equivalence (a trivial cofibration). -/
theorem vrefl_trivial (x : Pᵒᵖ) :
    IsCofibration (vrefl (p.app x)) ∧ (vrefl (p.app x)).IsEquivalence :=
  ⟨vrefl_injective _, (vreflEquiv _).isEquivalence_functor⟩

end IdDiag

end GroupoidModel
