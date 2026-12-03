/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.StackLogic

/-!
# Belfiore–Bennequin, Theorem 2.3: the groupoid model

Thm 2.3 (p. 42) asks for a Martin-Löf structure on the geometric fibrations of the stacks of a DNN.
Its proof follows Arndt–Kapulkin: pullback along a fibration must have a left adjoint `Σ_f` and a
right adjoint `Π_f`, both preserving fibrations, and identity types come from path objects. For
stacks in groupoids the fibrations are the **isofibrations**; this is the groupoid model of
Hofmann–Streicher.

This file:
* `IsIsofibration`: every arrow out of `p e` lifts, strictly, to an arrow out of `e`.
* `isIsofibration_iff_isPreFibered`: between groupoids this is exactly Mathlib's (pre)fibration, so
  the results of `Fibrations.lean` and `StackLogic.lean` apply to isofibrations.
* `IsIsofibration.comp`: isofibrations compose (the `Σ` part of Thm 2.3, for groupoids).
* `isIsofibration_id`, `IsIsofibration.of_iso`: identities and isomorphisms of groupoids are
  isofibrations.
* Substitution: the strict pullback `A ×_B E` (`Pb`), a groupoid; the square commutes
  (`pb_comm`); its universal property (`pbLift`, `pbLift_fst`, `pbLift_snd`, `pbLift_unique`); and
  the pullback of an isofibration is an isofibration (`IsIsofibration.pullback`): substitution
  preserves types.
* Identity types: the path groupoid `A^{0↔1}` (`Path`), reflexivity `r` and endpoints `Id_A`,
  with `Id_A ∘ r = Δ` (`endpoints_refl`, p. 42); `Id_A` is an isofibration
  (`endpoints_isIsofibration`); `r` is injective on objects and an equivalence (`refl_injective`,
  `reflEquiv`), a trivial cofibration.
* The first condition of Arndt–Kapulkin: trivial cofibrations (injective on objects and
  equivalences) are stable under pullback along isofibrations (`trivialCofibration_pullback`).
* `Π` over the empty context: the groupoid of sections of `q : X ⥤ E₀` (`Sect`),
  with evaluation `ev`, abstraction `lam`, the β-rule (`ev_lam`) and the η-rule (`lam_ev`): `λ` and
  evaluation are inverse, so the sections form the exponential of groupoids over `E₀`.

The rest of Thm 2.3: `Π` over a context in `GroupoidPi.lean`, identity types in context and `J` in
`GroupoidId.lean`, the structure assembled in `GroupoidML.lean`, and its lift to the poset of a
network in `GroupoidDiag.lean` and the modules that follow it, assembled in `GroupoidNetML.lean`.
-/

open CategoryTheory

namespace GroupoidModel

variable {E B C : Type*} [Groupoid E] [Groupoid B] [Groupoid C]

/-- An isofibration of groupoids: every arrow out of `p e` lifts, strictly, to an arrow out of `e`.
-/
def IsIsofibration (p : E ⥤ B) : Prop :=
  ∀ (e : E) {b : B} (β : p.obj e ⟶ b), ∃ (e' : E) (φ : e ⟶ e') (h : p.obj e' = b),
    p.map φ ≫ eqToHom h = β

/-- Between groupoids, isofibrations are exactly Mathlib's prefibrations (every arrow is cartesian).
-/
theorem isIsofibration_iff_isPreFibered (p : E ⥤ B) : IsIsofibration p ↔ p.IsPreFibered := by
  constructor
  · intro hp
    refine ⟨fun {a R} f => ?_⟩
    obtain ⟨e', ψ, h, hψ⟩ := hp a (inv f)
    refine ⟨e', inv ψ, ?_⟩
    have hlift : p.IsHomLift f (inv ψ) := by
      refine IsHomLift.of_fac' p f _ h rfl ?_
      have h1 : p.map ψ = inv f ≫ eqToHom h.symm := by
        rw [← hψ]; simp
      rw [Functor.map_inv]
      apply IsIso.inv_eq_of_hom_inv_id
      rw [h1]
      simp
    infer_instance
  · intro hp e b β
    obtain ⟨η, φ, h, hφ⟩ := StackLogic.exists_lift p (inv β)
    refine ⟨η, inv φ, h, ?_⟩
    rw [Functor.map_inv, IsIso.inv_comp_eq, hφ]
    simp

/-- **Thm 2.3, `Σ` part, for groupoids**: isofibrations compose. -/
theorem IsIsofibration.comp {p : E ⥤ B} {q : B ⥤ C} (hp : IsIsofibration p)
    (hq : IsIsofibration q) : IsIsofibration (p ⋙ q) := by
  intro e c γ
  obtain ⟨b', φ₁, h₁, hφ₁⟩ := hq (p.obj e) γ
  obtain ⟨e', φ, h, hφ⟩ := hp e φ₁
  refine ⟨e', φ, (congrArg q.obj h).trans h₁, ?_⟩
  have : p.map φ = φ₁ ≫ eqToHom h.symm := by rw [← hφ]; simp
  simp only [Functor.comp_map, this, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  rw [← hφ₁]

/-- The identity is an isofibration. -/
theorem isIsofibration_id : IsIsofibration (𝟭 E) := fun e _ β => ⟨_, β, rfl, by simp⟩

/-- An isomorphism of groupoids is an isofibration. -/
theorem IsIsofibration.of_iso (F : E ≌ B) (hF : ∀ b, ∃ e, F.functor.obj e = b)
    [F.functor.Full] : IsIsofibration F.functor := by
  intro e b β
  obtain ⟨e', rfl⟩ := hF b
  exact ⟨e', F.functor.preimage β, rfl, by simp⟩

/-! ## Milestone M2: the strict pullback (substitution)

The base change of a type `p : E ⥤ B` along a substitution `f : A ⥤ B` is the strict pullback
`A ×_B E`, whose objects are pairs `(a, e)` with `f a = p e`. -/

section Pullback

variable {A : Type*} [Groupoid A] (p : E ⥤ B) (f : A ⥤ B)

/-- Objects of the strict pullback `A ×_B E`. -/
structure Pb where
  /-- The component in `A`. -/
  a : A
  /-- The component in `E`. -/
  e : E
  h : f.obj a = p.obj e

variable {p f}

/-- Morphisms of the strict pullback: a commuting pair of morphisms. -/
@[ext] structure PbHom (x y : Pb p f) where
  /-- The arrow in `A`. -/
  fst : x.a ⟶ y.a
  /-- The arrow in `E`. -/
  snd : x.e ⟶ y.e
  w : f.map fst ≫ eqToHom y.h = eqToHom x.h ≫ p.map snd

instance : Category (Pb p f) where
  Hom := PbHom
  id x := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp u v := ⟨u.fst ≫ v.fst, u.snd ≫ v.snd, by
    rw [Functor.map_comp, Category.assoc, v.w, ← Category.assoc, u.w, Category.assoc,
      Functor.map_comp]⟩

@[ext] lemma Pb.hom_ext {x y : Pb p f} {u v : x ⟶ y} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) :
    u = v := PbHom.ext h1 h2

@[simp] lemma Pb.id_fst (x : Pb p f) : (𝟙 x : x ⟶ x).fst = 𝟙 _ := rfl
@[simp] lemma Pb.id_snd (x : Pb p f) : (𝟙 x : x ⟶ x).snd = 𝟙 _ := rfl
@[simp] lemma Pb.comp_fst {x y z : Pb p f} (u : x ⟶ y) (v : y ⟶ z) :
    (u ≫ v).fst = u.fst ≫ v.fst := rfl
@[simp] lemma Pb.comp_snd {x y z : Pb p f} (u : x ⟶ y) (v : y ⟶ z) :
    (u ≫ v).snd = u.snd ≫ v.snd := rfl

noncomputable instance : Groupoid (Pb p f) where
  inv u := ⟨inv u.fst, inv u.snd, by
    rw [Functor.map_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, u.w]
    simp⟩
  inv_comp u := by ext <;> simp
  comp_inv u := by ext <;> simp

/-- The first projection `A ×_B E ⥤ A`: the substituted type `f^★p`. -/
def pbFst : Pb p f ⥤ A where
  obj x := x.a
  map u := u.fst

/-- The second projection `A ×_B E ⥤ E`. -/
def pbSnd : Pb p f ⥤ E where
  obj x := x.e
  map u := u.snd

/-- The pullback square commutes: `pbFst ⋙ f = pbSnd ⋙ p`. -/
theorem pb_comm : (pbFst (p := p) (f := f)) ⋙ f = pbSnd ⋙ p :=
  CategoryTheory.Functor.ext (fun x => x.h) (fun x y u => by
    simp only [Functor.comp_map, pbFst, pbSnd]
    rw [← Category.assoc, ← u.w, Category.assoc]
    erw [eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- **The universal property** (existence): a pair `g : T ⥤ A`, `k : T ⥤ E` with `g ⋙ f = k ⋙ p`
factors through the strict pullback. -/
def pbLift {T : Type*} [Groupoid T] (g : T ⥤ A) (k : T ⥤ E) (w : g ⋙ f = k ⋙ p) : T ⥤ Pb p f where
  obj t := ⟨g.obj t, k.obj t, Functor.congr_obj w t⟩
  map φ := ⟨g.map φ, k.map φ, by
    have := Functor.congr_hom w φ
    simp only [Functor.comp_map] at this
    rw [this]
    simp⟩
  map_id t := by ext <;> simp
  map_comp φ ψ := by ext <;> simp

theorem pbLift_fst {T : Type*} [Groupoid T] (g : T ⥤ A) (k : T ⥤ E) (w : g ⋙ f = k ⋙ p) :
    pbLift g k w ⋙ pbFst = g := rfl

theorem pbLift_snd {T : Type*} [Groupoid T] (g : T ⥤ A) (k : T ⥤ E) (w : g ⋙ f = k ⋙ p) :
    pbLift g k w ⋙ pbSnd = k := rfl

/-- **The universal property** (uniqueness): a functor into the pullback is determined by its two
projections. With `pbLift`, this makes `A ×_B E` a pullback in the category of groupoids. -/
theorem pbLift_unique {T : Type*} [Groupoid T] (g : T ⥤ A) (k : T ⥤ E) (w : g ⋙ f = k ⋙ p)
    (L : T ⥤ Pb p f) (h1 : L ⋙ pbFst = g) (h2 : L ⋙ pbSnd = k) : L = pbLift g k w := by
  subst h1 h2
  rfl

/-- **Substitution preserves types**: the pullback of an isofibration is an isofibration. -/
theorem IsIsofibration.pullback (hp : IsIsofibration p) :
    IsIsofibration (pbFst (p := p) (f := f)) := by
  intro x a' α
  obtain ⟨e', φ, h₁, hφ⟩ := hp x.e (eqToHom x.h.symm ≫ f.map α)
  refine ⟨⟨a', e', h₁.symm⟩, ⟨α, φ, ?_⟩, rfl, by change α ≫ eqToHom rfl = α; simp⟩
  have : p.map φ = eqToHom x.h.symm ≫ f.map α ≫ eqToHom h₁.symm := by
    rw [← Category.assoc, ← hφ]; simp
  rw [this]
  simp

end Pullback

/-! ## Milestone M4: identity types as path objects

The paper (p. 42): "the types of identities are fibrations `Id_A : I_A → A × A` equipped with a
cofibration `r : A → I_A` (with a section) such that `Id_A ∘ r = Δ` … given a groupoid `A`,
`Id_A = ({0 ↔ 1} ⇒ A)`". Here `I_A` is the groupoid of paths (isomorphisms) of `A`. -/

section Paths

variable (A : Type*) [Groupoid A]

/-- The path groupoid `A^{0↔1}`: an object is an arrow `a₀ ⟶ a₁` of `A`. -/
structure Path where
  /-- The source of the path. -/
  src : A
  /-- The target of the path. -/
  tgt : A
  /-- The arrow of `A`. -/
  path : src ⟶ tgt

variable {A}

/-- A morphism of paths: a commuting square. -/
@[ext] structure PathHom (x y : Path A) where
  /-- The arrow between the sources. -/
  s : x.src ⟶ y.src
  /-- The arrow between the targets. -/
  t : x.tgt ⟶ y.tgt
  w : x.path ≫ t = s ≫ y.path

instance : Category (Path A) where
  Hom := PathHom
  id x := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp u v := ⟨u.s ≫ v.s, u.t ≫ v.t, by
    rw [← Category.assoc, u.w, Category.assoc, v.w, Category.assoc]⟩

@[ext] lemma Path.hom_ext {x y : Path A} {u v : x ⟶ y} (h1 : u.s = v.s) (h2 : u.t = v.t) : u = v :=
  PathHom.ext h1 h2

@[simp] lemma Path.id_s (x : Path A) : (𝟙 x : x ⟶ x).s = 𝟙 _ := rfl
@[simp] lemma Path.id_t (x : Path A) : (𝟙 x : x ⟶ x).t = 𝟙 _ := rfl
@[simp] lemma Path.comp_s {x y z : Path A} (u : x ⟶ y) (v : y ⟶ z) : (u ≫ v).s = u.s ≫ v.s := rfl
@[simp] lemma Path.comp_t {x y z : Path A} (u : x ⟶ y) (v : y ⟶ z) : (u ≫ v).t = u.t ≫ v.t := rfl

noncomputable instance : Groupoid (Path A) where
  inv u := ⟨inv u.s, inv u.t, by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← u.w]
    simp⟩
  inv_comp u := by ext <;> simp
  comp_inv u := by ext <;> simp

/-- Reflexivity `r : A ⥤ A^{0↔1}`, `a ↦ 𝟙 a`. -/
def refl : A ⥤ Path A where
  obj a := ⟨a, a, 𝟙 a⟩
  map f := ⟨f, f, by simp⟩

/-- The source of a path. -/
def pathSrc : Path A ⥤ A where
  obj x := x.src
  map u := u.s

/-- The endpoints `Id_A : A^{0↔1} ⥤ A × A`. -/
def endpoints : Path A ⥤ A × A where
  obj x := (x.src, x.tgt)
  map u := (u.s, u.t)

/-- **`Id_A ∘ r = Δ`** (p. 42). -/
theorem endpoints_refl : refl ⋙ endpoints = (𝟭 A).prod' (𝟭 A) := rfl

/-- **The identity type is a type**: the endpoints map is an isofibration. -/
theorem endpoints_isIsofibration : IsIsofibration (endpoints (A := A)) := by
  intro x b u
  refine ⟨⟨b.1, b.2, inv u.1 ≫ x.path ≫ u.2⟩, ⟨u.1, u.2, by erw [IsIso.hom_inv_id_assoc]; rfl⟩,
    rfl, ?_⟩
  change (u.1, u.2) ≫ 𝟙 _ = u
  rw [Category.comp_id]
  rfl

/-- `r` is injective on objects: a cofibration of the canonical model structure on groupoids. -/
theorem refl_injective : Function.Injective (refl (A := A)).obj := fun _ _ h =>
  congrArg Path.src h

/-- `r` is an equivalence of groupoids, with inverse the source map: so `r` is a trivial
cofibration, and the identity types are path objects. -/
noncomputable def reflEquiv : A ≌ Path A :=
  CategoryTheory.Equivalence.mk refl pathSrc (Iso.refl _)
    (NatIso.ofComponents (fun x => asIso (⟨𝟙 _, x.path, by simp [refl, pathSrc]⟩ :
        (pathSrc ⋙ refl).obj x ⟶ x))
      (fun {x y} u => by
        ext
        · simp [refl, pathSrc]
        · simp [refl, pathSrc, u.w]))

end Paths

/-! ## Milestone M5 (first condition of Arndt–Kapulkin)

The canonical model structure on groupoids: fibrations = isofibrations, weak equivalences =
equivalences, cofibrations = functors injective on objects. The first condition for a *logical*
model category (Arndt–Kapulkin) is that trivial cofibrations are stable under pullback along
fibrations. -/

section ModelStructure

/-- A cofibration of groupoids: injective on objects. -/
def IsCofibration {A B' : Type*} [Groupoid A] [Groupoid B'] (i : A ⥤ B') : Prop :=
  Function.Injective i.obj

variable {A : Type*} [Groupoid A] {p : E ⥤ B} {i : A ⥤ B}

lemma Pb.ext' {x y : Pb p i} (ha : x.a = y.a) (he : x.e = y.e) : x = y := by
  cases x; cases y; simp only at ha he; subst ha he; rfl

/-- The pullback of a cofibration is a cofibration. -/
theorem pbSnd_isCofibration (hi : IsCofibration i) : IsCofibration (pbSnd (p := p) (f := i)) :=
  fun x y (h : x.e = y.e) => Pb.ext' (hi (by rw [x.h, y.h, h])) h

lemma pbSnd_faithful [i.Faithful] : (pbSnd (p := p) (f := i)).Faithful where
  map_injective {x y} u v (h : u.snd = v.snd) := by
    refine Pb.hom_ext (i.map_injective ?_) h
    have hu := u.w
    have hv := v.w
    rw [h, ← hv] at hu
    exact (cancel_mono _).1 hu

lemma pbSnd_full [i.Full] : (pbSnd (p := p) (f := i)).Full where
  map_surjective {x y} φ :=
    ⟨⟨i.preimage (eqToHom x.h ≫ p.map φ ≫ eqToHom y.h.symm), φ, by
      rw [Functor.map_preimage]
      simp only [Category.assoc]
      erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl⟩, rfl⟩

lemma pbSnd_essSurj (hp : IsIsofibration p) [i.EssSurj] : (pbSnd (p := p) (f := i)).EssSurj where
  mem_essImage e := by
    obtain ⟨e', φ, h, -⟩ := hp e (i.objObjPreimageIso (p.obj e)).inv
    exact ⟨⟨i.objPreimage (p.obj e), e', h.symm⟩, ⟨(asIso φ).symm⟩⟩

/-- **Arndt–Kapulkin, condition (1), for groupoids**: the pullback of a trivial cofibration along a
fibration (an isofibration) is a trivial cofibration. -/
theorem trivialCofibration_pullback (hp : IsIsofibration p) (hi : IsCofibration i)
    [i.IsEquivalence] :
    IsCofibration (pbSnd (p := p) (f := i)) ∧ (pbSnd (p := p) (f := i)).IsEquivalence := by
  refine ⟨pbSnd_isCofibration hi, ?_⟩
  have := pbSnd_faithful (p := p) (i := i)
  have := pbSnd_full (p := p) (i := i)
  have := pbSnd_essSurj (i := i) hp
  exact {}

end ModelStructure

/-! ## Milestone M3, first part: `Π` over the empty context

Over a point, the dependent product of `q : X ⥤ E` is the groupoid of its sections: functors
`s : E ⥤ X` with `s ⋙ q = 𝟭`, and vertical natural transformations. Evaluation and abstraction `λ`
satisfy the β-rule. The general `Π_f` (over a context, with transport along the fibres) builds on
this. -/

section Sections

universe w

variable {E₀ X : Type w} [Groupoid.{w} E₀] [Groupoid.{w} X] (q : X ⥤ E₀)

/-- A section of `q`: a functor `s : E₀ ⥤ X` with `s ⋙ q = 𝟭`. -/
structure Sect where
  /-- The functor. -/
  s : E₀ ⥤ X
  sec : s ⋙ q = 𝟭 E₀

variable {q}

lemma Sect.obj_eq (σ : Sect q) (e : E₀) : q.obj (σ.s.obj e) = e := Functor.congr_obj σ.sec e

/-- A vertical natural transformation between sections. -/
@[ext] structure SectHom (σ τ : Sect q) where
  /-- The natural transformation. -/
  θ : σ.s ⟶ τ.s
  vert : ∀ e, q.map (θ.app e) = eqToHom ((σ.obj_eq e).trans (τ.obj_eq e).symm)

instance : Category.{w} (Sect q) where
  Hom := SectHom
  id σ := ⟨𝟙 σ.s, fun e => by simp⟩
  comp u v := ⟨u.θ ≫ v.θ, fun e => by simp [u.vert, v.vert]⟩

@[ext] lemma Sect.hom_ext {σ τ : Sect q} {u v : σ ⟶ τ} (h : u.θ = v.θ) : u = v := SectHom.ext h

@[simp] lemma Sect.id_θ (σ : Sect q) : (𝟙 σ : σ ⟶ σ).θ = 𝟙 σ.s := rfl
@[simp] lemma Sect.comp_θ {σ τ υ : Sect q} (u : σ ⟶ τ) (v : τ ⟶ υ) : (u ≫ v).θ = u.θ ≫ v.θ := rfl

/-- The inverse of a vertical transformation, componentwise. -/
noncomputable def Sect.invθ {σ τ : Sect q} (u : σ ⟶ τ) : τ.s ⟶ σ.s :=
  (NatIso.ofComponents (fun e => asIso (u.θ.app e)) (fun f => u.θ.naturality f)).inv

@[simp] lemma Sect.invθ_app {σ τ : Sect q} (u : σ ⟶ τ) (e : E₀) :
    (Sect.invθ u).app e = inv (u.θ.app e) := rfl

noncomputable instance : Groupoid.{w} (Sect q) where
  inv u := ⟨Sect.invθ u, fun e => by
    rw [Sect.invθ_app, Functor.map_inv]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [u.vert]
    simp⟩
  inv_comp u := by ext : 1; ext e; simp
  comp_inv u := by ext : 1; ext e; simp

/-- Evaluation `ev : Π × E₀ ⥤ X`. -/
def ev : Sect q × E₀ ⥤ X where
  obj x := x.1.s.obj x.2
  map {x y} u := u.1.θ.app x.2 ≫ y.1.s.map u.2
  map_id x := by simp
  map_comp {x y z} u v := by
    simp only [prod_comp, Sect.comp_θ, NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [← Category.assoc (y.1.s.map u.2), v.1.θ.naturality u.2]
    simp only [Category.assoc]

/-- Abstraction `λ`: a functor `G : Z × E₀ ⥤ X` over `E₀` curries to a functor into the sections. -/
def lam {Z : Type w} [Groupoid.{w} Z] (G : Z × E₀ ⥤ X) (hG : G ⋙ q = CategoryTheory.Prod.snd Z E₀) :
    Z ⥤ Sect q where
  obj z := ⟨(Functor.curryObj G).obj z, CategoryTheory.Functor.ext
    (fun e => Functor.congr_obj hG (z, e)) (fun e e' φ => by
      exact Functor.congr_hom hG (Prod.mkHom (𝟙 z) φ))⟩
  map {z z'} ζ := ⟨(Functor.curryObj G).map ζ, fun e => by
    have := Functor.congr_hom hG (Prod.mkHom ζ (𝟙 e))
    simp only [Functor.comp_obj, Functor.comp_map, Prod.snd_obj, Prod.snd_map, Category.id_comp,
        eqToHom_trans] at this
    exact this⟩
  map_id z := by ext : 1; exact (Functor.curryObj G).map_id z
  map_comp ζ ζ' := by ext : 1; exact (Functor.curryObj G).map_comp ζ ζ'

/-- **β-rule**: evaluating an abstraction gives back the original functor. -/
theorem ev_lam {Z : Type w} [Groupoid.{w} Z] (G : Z × E₀ ⥤ X)
    (hG : G ⋙ q = CategoryTheory.Prod.snd Z E₀) :
    (lam G hG).prod (𝟭 E₀) ⋙ ev = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun x y u => by
    change G.map (Prod.mkHom u.1 (𝟙 x.2)) ≫ G.map (Prod.mkHom (𝟙 y.1) u.2) = 𝟙 _ ≫ G.map u ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, ← G.map_comp]
    congr 1
    ext <;> simp)

lemma Sect.ext' {σ τ : Sect q} (h : σ.s = τ.s) : σ = τ := by
  cases σ; cases τ; cases h; rfl

lemma Sect.eqToHom_θ {σ τ : Sect q} (h : σ = τ) : (eqToHom h).θ = eqToHom (congrArg Sect.s h) := by
  cases h; rfl

/-- Evaluation lies over `E₀`. -/
theorem ev_over {Z : Type w} [Groupoid.{w} Z] (H : Z ⥤ Sect q) :
    (H.prod (𝟭 E₀) ⋙ ev) ⋙ q = CategoryTheory.Prod.snd Z E₀ :=
  CategoryTheory.Functor.ext (fun x => (H.obj x.1).obj_eq x.2) (fun x y u => by
    change q.map ((H.map u.1).θ.app x.2 ≫ (H.obj y.1).s.map u.2) = _
    rw [Functor.map_comp, (H.map u.1).vert]
    have := Functor.congr_hom (H.obj y.1).sec u.2
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [this]
    simp
    rfl)

/-- **η-rule**: every functor into the sections is the abstraction of its evaluation. So `λ` and
evaluation are inverse: `Π` over a point is the exponential in groupoids over `E₀`. -/
theorem lam_ev {Z : Type w} [Groupoid.{w} Z] (H : Z ⥤ Sect q) :
    lam (H.prod (𝟭 E₀) ⋙ ev) (ev_over H) = H := by
  have hobj : ∀ z, (lam (H.prod (𝟭 E₀) ⋙ ev) (ev_over H)).obj z = H.obj z := fun z =>
    Sect.ext' (CategoryTheory.Functor.ext (fun _ => rfl) (fun e e' φ => by
      change (H.map (𝟙 z)).θ.app e ≫ (H.obj z).s.map φ = 𝟙 _ ≫ (H.obj z).s.map φ ≫ 𝟙 _
      rw [CategoryTheory.Functor.map_id]
      simp))
  refine CategoryTheory.Functor.ext hobj (fun z z' ζ => ?_)
  ext e
  simp only [Sect.comp_θ, NatTrans.comp_app, Sect.eqToHom_θ, eqToHom_app]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (H.map ζ).θ.app e ≫ (H.obj z').s.map (𝟙 e) = (H.map ζ).θ.app e
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

end Sections

end GroupoidModel
