/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidSplit

/-!
# Theorem 2.3 over the poset of a network: split types are closed under the type formers

Split types (`DSplit`, normal cleavages commuting with the restrictions) are stable under `Σ`
(composition), substitution (pullback) and identity types.
-/

open CategoryTheory Functor Opposite

namespace GroupoidModel

universe w

lemma isHomLift_comp_functor {X E C : Type*} [Category X] [Category E] [Category C]
    {p : X ⥤ E} {q : E ⥤ C} {R S : C} {a b : E} {x y : X} (g : R ⟶ S) (f : a ⟶ b) (φ : x ⟶ y)
    [p.IsHomLift f φ] [q.IsHomLift g f] : (p ⋙ q).IsHomLift g φ := by
  refine IsHomLift.of_fac' _ g φ ((congrArg q.obj (IsHomLift.domain_eq p f φ)).trans
    (IsHomLift.domain_eq q g f)) ((congrArg q.obj (IsHomLift.codomain_eq p f φ)).trans
    (IsHomLift.codomain_eq q g f)) ?_
  rw [Functor.comp_map, IsHomLift.fac' p f φ, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map, IsHomLift.fac' q g f]
  simp

/-! ## `Σ`: composition of cleavages -/

section CleavageComp

variable {X E C : Type w} [Groupoid.{w} X] [Groupoid.{w} E] [Groupoid.{w} C]

/-- The composite cleavage: lift along `q`, then along `p`. -/
noncomputable def Cleavage.comp {p : X ⥤ E} {q : E ⥤ C} (cp : Cleavage p) (cq : Cleavage q) :
    Cleavage (p ⋙ q) where
  lift x _ γ :=
    have := (cq.lift (p.obj x) γ).lies
    have := (cp.lift x (cq.lift (p.obj x) γ).κ).lies
    ⟨(cp.lift x (cq.lift (p.obj x) γ).κ).y, (cp.lift x (cq.lift (p.obj x) γ).κ).κ,
      isHomLift_comp_functor γ (cq.lift (p.obj x) γ).κ _⟩
  normal_y x _ γ he hγ := by
    have h1 := cq.normal_y (p.obj x) γ he hγ
    have h2 := eqToHom_of_heq h1.symm _ (cq.normal_κ (p.obj x) γ he hγ)
    exact cp.normal_y x _ h1.symm h2
  normal_κ x _ γ he hγ := by
    have h1 := cq.normal_y (p.obj x) γ he hγ
    have h2 := eqToHom_of_heq h1.symm _ (cq.normal_κ (p.obj x) γ he hγ)
    exact cp.normal_κ x _ h1.symm h2

end CleavageComp

/-! ## Substitution: the pullback cleavage -/

section CleavagePb

variable {E B A : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} A]

lemma Pb.mk_eq {p : E ⥤ B} {f : A ⥤ B} {a a' : A} {e e' : E} (ha : a = a') (he : e = e')
    (h : f.obj a = p.obj e) (h' : f.obj a' = p.obj e') : (⟨a, e, h⟩ : Pb p f) = ⟨a', e', h'⟩ := by
  subst ha he; rfl

/-- The pullback lift: lift the image of the arrow along `p`. -/
noncomputable def pbNLift {p : E ⥤ B} {f : A ⥤ B} (c : Cleavage p) (x : Pb p f) {a' : A}
    (α : pbFst.obj x ⟶ a') : NLift (pbFst (p := p) (f := f)) x α := by
  have hL := (c.lift x.e (eqToHom x.h.symm ≫ f.map α)).lies
  have hc := IsHomLift.codomain_eq p (eqToHom x.h.symm ≫ f.map α)
    (c.lift x.e (eqToHom x.h.symm ≫ f.map α)).κ
  refine ⟨⟨a', (c.lift x.e (eqToHom x.h.symm ≫ f.map α)).y, hc.symm⟩,
    ⟨α, (c.lift x.e (eqToHom x.h.symm ≫ f.map α)).κ, ?_⟩, ?_⟩
  · rw [IsHomLift.fac' p (eqToHom x.h.symm ≫ f.map α)]; simp
  · exact IsHomLift.of_fac' _ _ _ rfl rfl (by change α = eqToHom rfl ≫ α ≫ eqToHom rfl; simp)

/-- The pullback cleavage. -/
noncomputable def Cleavage.pullback {p : E ⥤ B} {f : A ⥤ B} (c : Cleavage p) :
    Cleavage (pbFst (p := p) (f := f)) where
  lift x _ α := pbNLift c x α
  normal_y x a' α he hα := by
    subst hα he
    obtain ⟨a, e, h⟩ := x
    exact Pb.mk_eq rfl (c.normal_y e _ h.symm (by erw [f.map_id, Category.comp_id]; try rfl)) _ _
  normal_κ x a' α he hα := by
    subst hα he
    obtain ⟨a, e, h⟩ := x
    exact pbHom_heq rfl (Pb.mk_eq rfl
        (c.normal_y e _ h.symm (by erw [f.map_id, Category.comp_id]; try rfl)) _ _) HEq.rfl
      (c.normal_κ e _ h.symm (by erw [f.map_id, Category.comp_id]; try rfl))

end CleavagePb

/-! ## Identity types: the canonical cleavage of the endpoints -/

section CleavageId

variable {E B : Type w} [Groupoid.{w} E] [Groupoid.{w} B]

lemma conj_vert (p : E ⥤ B) {a a' b b' : E} (f₁ : a ⟶ a') (π : a ⟶ b) (f₂ : b ⟶ b')
    (h : p.obj a = p.obj b) (h' : p.obj a' = p.obj b') (hv : p.map π = eqToHom h)
    (hw : p.map f₁ ≫ eqToHom h' = eqToHom h ≫ p.map f₂) :
    p.map (inv f₁ ≫ π ≫ f₂) = eqToHom h' := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, hv, IsIso.inv_comp_eq, hw]

/-- The canonical lift of the endpoints: conjugate the path. No choice is involved. -/
noncomputable def vendNLift (p : E ⥤ B) (x : VPath p) {z : Pb p p} (u : (vendpoints p).obj x ⟶ z) :
    NLift (vendpoints p) x u where
  y := ⟨z.a, z.e, inv u.fst ≫ x.path ≫ u.snd, z.h, by
    exact conj_vert p u.fst x.path u.snd x.h z.h x.vert u.w⟩
  κ := ⟨u.fst, u.snd, (IsIso.hom_inv_id_assoc u.fst _).symm⟩
  lies := IsHomLift.of_fac' _ _ _ rfl rfl (by
    erw [Category.id_comp]; exact (Category.comp_id u).symm)

/-- **The identity type carries a canonical cleavage.** -/
noncomputable def vendCleavage (p : E ⥤ B) : Cleavage (vendpoints p) where
  lift x _ u := vendNLift p x u
  normal_y x _ u he hu := by
    subst hu he
    obtain ⟨a, b, f, h, v⟩ := x
    refine VPath.mk_eq _ _ ?_ _ _ _ _
    simp only [eqToHom_refl, Pb.id_fst, IsIso.inv_id, Pb.id_snd, Category.id_comp]
    exact Category.comp_id _
  normal_κ x _ u he hu := by
    subst hu he
    obtain ⟨a, b, f, h, v⟩ := x
    refine VPath.hom_heq rfl (VPath.mk_eq _ _ ?_ _ _ _ _) HEq.rfl HEq.rfl
    simp only [eqToHom_refl, Pb.id_fst, IsIso.inv_id, Pb.id_snd, Category.id_comp]
    exact Category.comp_id _

@[simp] lemma vendCleavage_y_path (p : E ⥤ B) (x : VPath p) {z : Pb p p}
    (u : (vendpoints p).obj x ⟶ z) :
    ((vendCleavage p).lift x u).y.path = inv u.fst ≫ x.path ≫ u.snd :=
  rfl
@[simp] lemma vendCleavage_κ_s (p : E ⥤ B) (x : VPath p) {z : Pb p p}
    (u : (vendpoints p).obj x ⟶ z) : ((vendCleavage p).lift x u).κ.s = u.fst := rfl
@[simp] lemma vendCleavage_κ_t (p : E ⥤ B) (x : VPath p) {z : Pb p p}
    (u : (vendpoints p).obj x ⟶ z) : ((vendCleavage p).lift x u).κ.t = u.snd := rfl

end CleavageId

lemma Pb.eqToHom_fst {E B A : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} A]
    {p : E ⥤ B} {f : A ⥤ B} {x y : Pb p f} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg Pb.a h) := by subst h; rfl
lemma Pb.eqToHom_snd {E B A : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} A]
    {p : E ⥤ B} {f : A ⥤ B} {x y : Pb p f} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg Pb.e h) := by subst h; rfl

variable {P : Type w} [Preorder P]

/-- The restriction property of a split type, with the data presented up to equality. -/
lemma DSplit.res' {E B : GDiag P} {p : E ⟶ B} (s : DSplit p) {x y : P} (h : y ≤ x)
    (e : E.obj (op x)) {b : B.obj (op x)} (f : (p.app (op x)).obj e ⟶ b) (e' : E.obj (op y))
    (he : (E.res h).obj e = e') {b' : B.obj (op y)} (hb : (B.res h).obj b = b')
    (g : (p.app (op y)).obj e' ⟶ b') (hg : HEq g ((B.res h).map f)) :
    (E.res h).obj ((s.cl x).lift e f).y = ((s.cl y).lift e' g).y ∧
      HEq ((E.res h).map ((s.cl x).lift e f).κ) ((s.cl y).lift e' g).κ := by
  have c := (s.cl y).lift_congr he hb
    ((eqToHom_comp_heq _ (Functor.congr_obj (res_nat p h) e)).trans hg.symm)
  exact ⟨(s.res_y h e f).trans c.1, (s.res_κ h e f).trans c.2⟩

/-- **`Σ` for split types**: the composite of split types is split. -/
noncomputable def DSplit.comp {X E C : GDiag P} {p : X ⟶ E} {q : E ⟶ C} (sp : DSplit p)
    (sq : DSplit q) : DSplit (p ≫ q) where
  cl x := (sp.cl x).comp (sq.cl x)
  res_y h e _ f := by
    have k1 := sq.res' h _ f _ (Functor.congr_obj (res_nat p h) e).symm rfl
      (eqToHom (Functor.congr_obj (res_nat (p ≫ q) h) e) ≫ (C.res h).map f) (eqToHom_comp_heq _ _)
    exact (sp.res' h e _ _ rfl k1.1 _ k1.2.symm).1
  res_κ h e _ f := by
    have k1 := sq.res' h _ f _ (Functor.congr_obj (res_nat p h) e).symm rfl
      (eqToHom (Functor.congr_obj (res_nat (p ≫ q) h) e) ≫ (C.res h).map f) (eqToHom_comp_heq _ _)
    exact (sp.res' h e _ _ rfl k1.1 _ k1.2.symm).2


/-- The image of `f.map α` under restriction, up to `eqToHom`s. -/
lemma pb_res_heq {E B A : GDiag P} (p : E ⟶ B) (f : A ⟶ B) {x y : P} (h : y ≤ x)
    (z : Pb (p.app (op x)) (f.app (op x))) {a' : A.obj (op x)} (α : z.a ⟶ a')
    (z' : Pb (p.app (op y)) (f.app (op y)))
    (hz : z'.a = (A.res h).obj z.a) :
    HEq (eqToHom z'.h.symm ≫ (f.app (op y)).map (eqToHom hz ≫ (A.res h).map α))
      ((B.res h).map (eqToHom z.h.symm ≫ (f.app (op x)).map α)) := by
  have hnat := (conj_eqToHom_iff_heq _ _ _ (Functor.congr_obj (res_nat f h) a')).1
    (Functor.congr_hom (res_nat f h) α)
  exact (eqToHom_comp_heq _ _).trans ((heq_map_eqToHom_comp _ _ _).trans
    (hnat.trans (heq_map_eqToHom_comp (B.res h) _ ((f.app (op x)).map α)).symm))

/-- **Substitution for split types**: the pullback of a split type is split. -/
noncomputable def DSplit.pullback {E B A : GDiag P} {p : E ⟶ B} (s : DSplit p) (f : A ⟶ B) :
    DSplit (pbDiagFst p f) where
  cl x := (s.cl x).pullback (f := f.app (op x))
  res_y h z _ α := by
    have k := s.res' h z.e (eqToHom z.h.symm ≫ (f.app _).map α) _ rfl
      (Functor.congr_obj (res_nat f h) _).symm _
          (pb_res_heq p f h z α (((pbDiag p f).res h).obj z) rfl)
    exact Pb.mk_eq rfl k.1 _ _
  res_κ h z _ α := by
    have k := s.res' h z.e (eqToHom z.h.symm ≫ (f.app _).map α) _ rfl
      (Functor.congr_obj (res_nat f h) _).symm _
          (pb_res_heq p f h z α (((pbDiag p f).res h).obj z) rfl)
    exact pbHom_heq rfl (Pb.mk_eq rfl k.1 _ _) (eqToHom_comp_heq _ _).symm k.2

lemma eqToHom_comp_eq_self {C : Type*} [Category C] {a b : C} (h : a = a) (v : a ⟶ b) :
    eqToHom h ≫ v = v := by simp

/-- **Identity types are split**: the canonical cleavage of the endpoints commutes with restriction
(on the nose: the lift is a conjugation, and functors preserve conjugations). -/
noncomputable def vendpointsDiag_split {E B : GDiag P} (p : E ⟶ B) : DSplit (vendpointsDiag p) :=
  have hy :
      ∀ {x y : P} (h : y ≤ x) (π : VPath (p.app (op x))) (z : Pb (p.app (op x)) (p.app (op x)))
      (u : (vendpoints (p.app (op x))).obj π ⟶ z),
      ((vpathDiag p).res h).obj ((vendCleavage (p.app (op x))).lift π u).y =
        ((vendCleavage (p.app (op y))).lift (((vpathDiag p).res h).obj π)
          (eqToHom (Functor.congr_obj (res_nat (vendpointsDiag p) h) π) ≫
            ((pbDiag p p).res h).map u)).y := fun h π z u =>
    VPath.mk_eq _ _ (by
      erw [eqToHom_comp_eq_self]
      change (E.res h).map (inv u.fst ≫ π.path ≫ u.snd) =
        inv ((E.res h).map u.fst) ≫ (E.res h).map π.path ≫ (E.res h).map u.snd
      exact map_inv_comp_comp (E.res h) u.fst π.path u.snd) _ _ _ _
  { cl := fun x => vendCleavage (p.app (op x))
    res_y := fun h π z u => hy h π z u
    res_κ := fun h π z u => VPath.hom_heq rfl (hy h π z u)
      (heq_of_eq (by erw [eqToHom_comp_eq_self]; rfl))
      (heq_of_eq (by erw [eqToHom_comp_eq_self]; rfl)) }

end GroupoidModel
