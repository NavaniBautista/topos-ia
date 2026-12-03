/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidDiagPi

/-!
# Theorem 2.3 over the poset of a network: split types and `J`

Over the poset, the constructions that *choose* lifts (`J`, and the transport that makes `Π_p q ⟶ B`
a type) are natural only if the choices commute with the restrictions. The standard way to obtain
strict models is to work with **split types**: types equipped with chosen lifts (a *cleavage*) that
are normalized (identities over identities) and, over the poset, commute with the restriction
functors.

* `Cleavage q`: a normal cleavage of a functor between groupoids; every isofibration has one
  (`IsIsofibration.cleavage`, the normalized lifts of `GroupoidId.lean`), and a functor with a
  cleavage is an isofibration.
* `vJC`: the eliminator `J` built from *any* normal cleavage, with the section property and the
  strict computation rule.
* `DSplit q`: over the poset, normal cleavages at every level commuting with the restrictions.
* `dvJ`: for a split type `q` over the identity type of `p` and a term `d` over the reflexivity
  paths, **`J` over the network**: a natural section of `q` with `J(d) ∘ r = d`.
-/

open CategoryTheory Functor Opposite

namespace GroupoidModel

universe w

/-! ## Normal cleavages -/

section Cleavage

variable {X E : Type w} [Groupoid.{w} X] [Groupoid.{w} E]

/-- A **normal cleavage** of `q : X ⥤ E`: a chosen lift of every arrow out of every `q x`, which is
the identity on the `eqToHom`s. -/
structure Cleavage (q : X ⥤ E) where
  /-- The chosen lift of each arrow out of each `q x`. -/
  lift : ∀ (x : X) {e : E} (f : q.obj x ⟶ e), NLift q x f
  normal_y : ∀ (x : X) {e : E} (f : q.obj x ⟶ e) (he : q.obj x = e),
      f = eqToHom he → (lift x f).y = x
  normal_κ : ∀ (x : X) {e : E} (f : q.obj x ⟶ e) (he : q.obj x = e), f = eqToHom he →
    HEq (lift x f).κ (𝟙 x)

/-- Every isofibration has a normal cleavage: the normalized lifts. -/
noncomputable def IsIsofibration.cleavage {q : X ⥤ E} (hq : IsIsofibration q) : Cleavage q where
  lift := nlift hq
  normal_y x _ f he hf := nlift_eq hq x f he hf
  normal_κ x _ f he hf := nlift_κ_heq hq x f he hf

/-- A functor with a cleavage is an isofibration. -/
theorem Cleavage.isIsofibration {q : X ⥤ E} (c : Cleavage q) : IsIsofibration q := fun x _ f => by
  have := (c.lift x f).lies
  refine ⟨(c.lift x f).y, (c.lift x f).κ, IsHomLift.codomain_eq q f (c.lift x f).κ, ?_⟩
  rw [IsHomLift.fac' q f (c.lift x f).κ]
  simp

/-- Lifts of equal data are equal. -/
lemma Cleavage.lift_congr {q : X ⥤ E} (c : Cleavage q) {x₁ x₂ : X} {e₁ e₂ : E} (hx : x₁ = x₂)
    (he : e₁ = e₂) {f₁ : q.obj x₁ ⟶ e₁} {f₂ : q.obj x₂ ⟶ e₂} (hf : HEq f₁ f₂) :
    (c.lift x₁ f₁).y = (c.lift x₂ f₂).y ∧ HEq (c.lift x₁ f₁).κ (c.lift x₂ f₂).κ := by
  subst hx he
  cases hf
  exact ⟨rfl, HEq.rfl⟩

end Cleavage

/-! ## The eliminator `J` from any normal cleavage -/

section ElimC

variable {E B X : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] {p : E ⥤ B}
  {q : X ⥤ VPath p} (c : Cleavage q) (d : E ⥤ X) (hd : d ⋙ q = vrefl p)

/-- The chosen lift of `vcontr x` out of `d (src x)`. -/
noncomputable def jLiftC (x : VPath p) :=
  c.lift (d.obj x.src) (eqToHom (d_obj d hd x.src) ≫ vcontr p x)

/-- **`J` from a normal cleavage**: from a term `d` over the reflexivity paths, a section of `q`. -/
noncomputable def vJC : VPath p ⥤ X where
  obj x := (jLiftC c d hd x).y
  map {x y} u := inv (jLiftC c d hd x).κ ≫ d.map u.s ≫ (jLiftC c d hd y).κ
  map_id x := by simp
  map_comp {x y z} u v := by simp

theorem vJC_isHomLift {x y : VPath p} (u : x ⟶ y) : q.IsHomLift u ((vJC c d hd).map u) := by
  change q.IsHomLift u (inv (jLiftC c d hd x).κ ≫ d.map u.s ≫ (jLiftC c d hd y).κ)
  have := (jLiftC c d hd x).lies
  have := (jLiftC c d hd y).lies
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

/-- `J(d)` is a section of `q`. -/
theorem vJC_section : vJC c d hd ⋙ q = 𝟭 (VPath p) :=
  functor_ext_of_isHomLift _ _
    (fun x => @IsHomLift.codomain_eq _ _ _ _ q _ _ _ _ _ _ (jLiftC c d hd x).lies)
    (fun u => vJC_isHomLift c d hd u)

/-- **Computation rule**, strictly: `vrefl ⋙ J(d) = d`. -/
theorem vrefl_vJC : vrefl p ⋙ vJC c d hd = d := by
  have hf : ∀ e, eqToHom (d_obj d hd e) ≫ vcontr p ((vrefl p).obj e) = eqToHom (d_obj d hd e) :=
    fun e => Category.comp_id _
  have hobj : ∀ e, (vJC c d hd).obj ((vrefl p).obj e) = d.obj e := fun e =>
    c.normal_y _ _ (d_obj d hd e) (hf e)
  refine CategoryTheory.Functor.ext hobj (fun e e' f => ?_)
  change inv (jLiftC c d hd ((vrefl p).obj e)).κ ≫ d.map f ≫
      (jLiftC c d hd ((vrefl p).obj e')).κ = _
  rw [eqToHom_of_heq (hobj e).symm (jLiftC c d hd ((vrefl p).obj e)).κ
      (c.normal_κ _ _ (d_obj d hd e) (hf e)),
    eqToHom_of_heq (hobj e').symm (jLiftC c d hd ((vrefl p).obj e')).κ
      (c.normal_κ _ _ (d_obj d hd e') (hf e'))]
  erw [inv_eqToHom]
  rfl

end ElimC

/-! ## Split types over the poset -/

variable {P : Type w} [Preorder P]

/-- A **split type** over the network: normal cleavages at every level, commuting with restriction.
-/
structure DSplit {E B : GDiag P} (p : E ⟶ B) where
  /-- The normal cleavage at each point. -/
  cl : ∀ x : P, Cleavage (p.app (op x))
  res_y : ∀ {x y : P} (h : y ≤ x) (e : E.obj (op x)) {b : B.obj (op x)}
    (f : (p.app (op x)).obj e ⟶ b),
    (E.res h).obj ((cl x).lift e f).y = ((cl y).lift ((E.res h).obj e)
      (eqToHom (Functor.congr_obj (res_nat p h) e) ≫ (B.res h).map f)).y
  res_κ : ∀ {x y : P} (h : y ≤ x) (e : E.obj (op x)) {b : B.obj (op x)}
    (f : (p.app (op x)).obj e ⟶ b),
    HEq ((E.res h).map ((cl x).lift e f).κ) ((cl y).lift ((E.res h).obj e)
      (eqToHom (Functor.congr_obj (res_nat p h) e) ≫ (B.res h).map f)).κ

/-- A split type is a type. -/
theorem DSplit.isDType {E B : GDiag P} {p : E ⟶ B} (s : DSplit p) : IsDType p :=
  fun x => (s.cl (unop x)).isIsofibration

/-! ## `J` over the network -/

section ElimNet

variable {E B X : GDiag P} {p : E ⟶ B} {q : X ⟶ vpathDiag p} (s : DSplit q) (d : E ⟶ X)
  (hd : d ≫ q = vreflDiag p)

include hd in
lemma hd_at (x : P) : d.app (op x) ⋙ q.app (op x) = vrefl (p.app (op x)) :=
  congrArg (fun t => NatTrans.app t (op x)) hd

lemma VPath.hom_heq {E₀ B₀ : Type w} [Groupoid.{w} E₀] [Groupoid.{w} B₀] {p₀ : E₀ ⥤ B₀}
    {a b a' b' : VPath p₀} (ha : a = a') (hb : b = b') {u : a ⟶ b} {u' : a' ⟶ b'}
    (hs : HEq u.s u'.s) (ht : HEq u.t u'.t) : HEq u u' := by
  subst ha hb
  exact heq_of_eq (VPath.hom_ext (eq_of_heq hs) (eq_of_heq ht))

lemma heq_map_eqToHom_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b c : C}
    (h : a = b) (v : b ⟶ c) : HEq (F.map (eqToHom h ≫ v)) (F.map v) := by
  subst h; simp

lemma map_inv_comp_comp {C D : Type*} [Groupoid C] [Category D] (F : C ⥤ D) {a b c e : C}
    (f : a ⟶ b) (g : a ⟶ c) (k : c ⟶ e) :
    F.map (inv f ≫ g ≫ k) = inv (F.map f) ≫ F.map g ≫ F.map k := by
  simp

/-- `vcontr` commutes with restriction, up to `HEq`. -/
lemma vcontr_res_heq {x y : P} (hle : y ≤ x) (π : VPath (p.app (op x))) :
    HEq (vcontr (p.app (op y)) (((vpathDiag p).res hle).obj π))
      (((vpathDiag p).res hle).map (vcontr (p.app (op x)) π)) := by
  refine VPath.hom_heq (VPath.mk_eq _ _ ((E.res hle).map_id π.src).symm _ _ _ _) rfl ?_ HEq.rfl
  exact heq_of_eq ((E.res hle).map_id π.src).symm

/-- The two lifts compared by the naturality of `J`. -/
lemma dvJ_lift_heq {x y : P} (hle : y ≤ x) (π : VPath (p.app (op x))) :
    HEq (eqToHom (d_obj (d.app (op y)) (hd_at d hd y) (((vpathDiag p).res hle).obj π).src) ≫
        vcontr (p.app (op y)) (((vpathDiag p).res hle).obj π))
      (eqToHom (Functor.congr_obj (res_nat q hle) ((d.app (op x)).obj π.src)) ≫
        ((vpathDiag p).res hle).map
          (eqToHom (d_obj (d.app (op x)) (hd_at d hd x) π.src) ≫ vcontr (p.app (op x)) π)) := by
  exact (eqToHom_comp_heq _ _).trans ((vcontr_res_heq hle π).trans
    ((heq_map_eqToHom_comp _ _ _).symm.trans (eqToHom_comp_heq _ _).symm))

/-- **`J` over the network**: for a split type `q` over the identity type of `p` and a term `d` over
the reflexivity paths, a natural transformation `J(d) : vpathDiag p ⟶ X`. -/
noncomputable def dvJ : vpathDiag p ⟶ X where
  app x := vJC (s.cl (unop x)) (d.app x) (hd_at d hd (unop x))
  naturality {x y} h := by
    have hle : unop y ≤ unop x := leOfHom h.unop
    refine Functor.hext (fun π => ?_) (fun π π' u => ?_)
    · have c1 := (s.cl (unop y)).lift_congr (Functor.congr_obj (d.naturality h) π.src) rfl
        (dvJ_lift_heq d hd hle π)
      exact c1.1.trans (s.res_y hle _ _).symm
    · have hx := Functor.congr_obj (d.naturality h) π.src
      have hx' := Functor.congr_obj (d.naturality h) π'.src
      have c1 := (s.cl (unop y)).lift_congr hx rfl (dvJ_lift_heq d hd hle π)
      have c1' := (s.cl (unop y)).lift_congr hx' rfl (dvJ_lift_heq d hd hle π')
      have ho := c1.1.trans (s.res_y hle _ _).symm
      have ho' := c1'.1.trans (s.res_y hle _ _).symm
      have k := c1.2.trans (s.res_κ hle _ _).symm
      have k' := c1'.2.trans (s.res_κ hle _ _).symm
      have hdm := (conj_eqToHom_iff_heq _ _ hx hx').1 (Functor.congr_hom (d.naturality h) u.s)
      change HEq (_ ≫ _ ≫ _) ((X.map h).map (_ ≫ _ ≫ _))
      refine HEq.trans ?_ (heq_of_eq (map_inv_comp_comp (X.map h) _ _ _)).symm
      exact heq_comp ho hx ho' (heq_inv hx ho k) (heq_comp hx hx' ho' hdm k')

/-- `J(d)` is a section of `q`. -/
theorem dvJ_section : dvJ s d hd ≫ q = 𝟙 (vpathDiag p) :=
  NatTrans.ext (funext fun x => vJC_section (s.cl (unop x)) (d.app x) (hd_at d hd (unop x)))

/-- **Computation rule over the network**, strictly: `J(d) ∘ r = d`. -/
theorem vreflDiag_dvJ : vreflDiag p ≫ dvJ s d hd = d :=
  NatTrans.ext (funext fun x => vrefl_vJC (s.cl (unop x)) (d.app x) (hd_at d hd (unop x)))

end ElimNet

end GroupoidModel
