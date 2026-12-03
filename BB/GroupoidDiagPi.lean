/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidDiag

/-!
# Theorem 2.3 over the poset of a network: `Π`

In a presheaf category, the dependent product cannot be computed level by level: at a point `x` it
involves the whole down-set `↓x` (Yoneda). For presheaves of groupoids over a preorder `P`, an
element of `(Π_p q)(x)` is a **compatible family of sections**: for every `y ≤ x`, a section `σ_y`
of `q_y` over the fibre of `p_y` (an object of `PiObj p_y q_y`), such that restriction along `z ≤ y`
carries `σ_y` to `σ_z` (on objects and on vertical arrows). A morphism is a compatible family of
morphisms of the `PiObj`. Restriction along `x' ≤ x` only forgets indices, so the diagram is
strictly functorial *by definition*; all the coherence lives in the compatibility conditions, stated
with `HEq`.

Results: `(Π_p q)(x)` is a groupoid (composition preserves compatibility because a restricted
factorization is a factorization); `dpiDiag p q` is a diagram, strictly functorial by definition;
the projection to `B` and the evaluation `(Π_p q) ×_B E ⟶ X` are natural; abstraction `dpiLam` is
natural; and the β-rule (`dpiEv_lam`), the η-rule (`dpiLam_ev`) and uniqueness (`dpiLam_unique`)
hold: in diagrams over the poset, evaluation is a universal arrow from the pullback `p^★` to `q`, so
`Π_p q` is the right adjoint of `p^★` (second condition of Arndt–Kapulkin over the network). That
`Π_p q ⟶ B` is again a type, and `J` over the poset, need lifts chosen compatibly with the
restrictions: `GroupoidSplit.lean` and `GroupoidSplitPi.lean`.
-/

open CategoryTheory Functor Opposite

namespace GroupoidModel

universe w

variable {P : Type w} [Preorder P]

namespace GDiag

/-- Restriction along `y ≤ x`. -/
abbrev res (E : GDiag P) {x y : P} (h : y ≤ x) : E.obj (op x) ⥤ E.obj (op y) :=
  E.map (homOfLE h).op

lemma res_comp (E : GDiag P) {x y z : P} (hy : y ≤ x) (hz : z ≤ y) :
    E.res hy ⋙ E.res hz = E.res (hz.trans hy) :=
  (E.map_comp (homOfLE hy).op (homOfLE hz).op).symm

lemma res_refl (E : GDiag P) (x : P) : E.res (le_refl x) = 𝟭 _ := E.map_id (op x)

end GDiag

section Bricks

variable {E B : GDiag P} (p : E ⟶ B)

lemma res_nat {x y : P} (h : y ≤ x) : E.res h ⋙ p.app (op y) = p.app (op x) ⋙ B.res h :=
  p.naturality (homOfLE h).op

/-- Restriction maps fibres to fibres. -/
lemma fib_res {x y : P} (h : y ≤ x) {e : E.obj (op x)} {b : B.obj (op x)}
    (he : (p.app (op x)).obj e = b) : (p.app (op y)).obj ((E.res h).obj e) = (B.res h).obj b :=
  (Functor.congr_obj (res_nat p h) e).trans (congrArg (B.res h).obj he)

/-- Restriction maps lifts to lifts. -/
lemma isHomLift_res {x y : P} (h : y ≤ x) {b b' : B.obj (op x)} (β : b ⟶ b') {e e' : E.obj (op x)}
    (φ : e ⟶ e') [(p.app (op x)).IsHomLift β φ] :
    (p.app (op y)).IsHomLift ((B.res h).map β) ((E.res h).map φ) := by
  apply IsHomLift.of_fac' _ _ _ (fib_res p h (IsHomLift.domain_eq _ β φ))
    (fib_res p h (IsHomLift.codomain_eq _ β φ))
  have h1 := Functor.congr_hom (res_nat p h) φ
  rw [Functor.comp_map, Functor.comp_map] at h1
  rw [h1, IsHomLift.fac' (p.app (op x)) β φ]
  simp [eqToHom_map]

/-- Lifts are transported along heterogeneous equalities of their bases. -/
lemma isHomLift_of_heq {𝒳 𝒮 : Type w} [Groupoid.{w} 𝒳] [Groupoid.{w} 𝒮] (q : 𝒳 ⥤ 𝒮) {R S R' S' : 𝒮}
    (hR : R = R') (hS : S = S') {f : R ⟶ S} {f' : R' ⟶ S'} (hf : HEq f f') {a b : 𝒳} (φ : a ⟶ b)
    [q.IsHomLift f φ] : q.IsHomLift f' φ := by
  subst hR hS
  cases hf
  infer_instance

/-- A vertical arrow, restricted, is vertical over the restricted base. -/
lemma vert_res {x y : P} (h : y ≤ x) {b : B.obj (op x)} {b' : B.obj (op y)}
    (hb : (B.res h).obj b = b')
    {e e' : E.obj (op x)} (u : e ⟶ e') (hu : (p.app (op x)).IsHomLift (𝟙 b) u) :
    (p.app (op y)).IsHomLift (𝟙 b') ((E.res h).map u) := by
  have := hu
  have := isHomLift_res p h (𝟙 b) u
  rw [CategoryTheory.Functor.map_id] at this
  subst hb
  exact this

/-- A lift, restricted, lifts the restricted base. -/
lemma lift_res {x y : P} (h : y ≤ x) {b₁ b₂ : B.obj (op x)} (β : b₁ ⟶ b₂) {c₁ c₂ : B.obj (op y)}
    (γ : c₁ ⟶ c₂) (h₁ : (B.res h).obj b₁ = c₁) (h₂ : (B.res h).obj b₂ = c₂)
    (hβ : HEq ((B.res h).map β) γ) {e e' : E.obj (op x)} (φ : e ⟶ e')
    (hφ : (p.app (op x)).IsHomLift β φ) : (p.app (op y)).IsHomLift γ ((E.res h).map φ) := by
  have := hφ
  have := isHomLift_res p h β φ
  exact isHomLift_of_heq _ h₁ h₂ hβ _

end Bricks

lemma heq_id_of_eq {C : Type*} [Category C] {a a' : C} (h : a = a') : HEq (𝟙 a) (𝟙 a') := by
  subst h; rfl

lemma heq_inv {C : Type*} [Groupoid C] {a b a' b' : C} (ha : a = a') (hb : b = b') {f : a ⟶ b}
    {f' : a' ⟶ b'} (hf : HEq f f') : HEq (inv f) (inv f') := by
  subst ha hb; cases hf; rfl

/-- The vertical action of a section, with the lift passed explicitly. -/
abbrev PiObj.vm {E₀ B₀ X₀ : Type w} [Groupoid.{w} E₀] [Groupoid.{w} B₀] [Groupoid.{w} X₀]
    {p₀ : E₀ ⥤ B₀} {q₀ : X₀ ⥤ E₀} (σ : PiObj p₀ q₀) {e e' : E₀} (u : e ⟶ e')
    (hu : p₀.IsHomLift (𝟙 σ.b) u) :=
  @PiObj.vmap _ _ _ _ _ _ _ _ σ _ _ u hu

/-- The components of a morphism of sections, with the lift passed explicitly. -/
abbrev PiHom.th {E₀ B₀ X₀ : Type w} [Groupoid.{w} E₀] [Groupoid.{w} B₀] [Groupoid.{w} X₀]
    {p₀ : E₀ ⥤ B₀} {q₀ : X₀ ⥤ E₀} {σ τ : PiObj p₀ q₀} (f : PiHom σ τ) {e e' : E₀} (φ : e ⟶ e')
    (hφ : p₀.IsHomLift f.β φ) :=
  @PiHom.θ _ _ _ _ _ _ _ _ _ _ f _ _ φ hφ

/-! ## `(Π_p q)(x)`: compatible families of sections -/

section DPi

variable {E B X : GDiag P} (p : E ⟶ B) (q : X ⟶ E)

/-- An object of `(Π_p q)(x)`: a compatible family of sections over the fibres at every `y ≤ x`. -/
structure DPiObj (x : P) where
  /-- The section over the fibres at each `y ≤ x`. -/
  σ : ∀ y : P, y ≤ x → PiObj (p.app (op y)) (q.app (op y))
  bc : ∀ (y z : P) (hy : y ≤ x) (hz : z ≤ y), (B.res hz).obj (σ y hy).b = (σ z (hz.trans hy)).b
  sc : ∀ (y z : P) (hy : y ≤ x) (hz : z ≤ y) (e : E.obj (op y))
    (he : (p.app (op y)).obj e = (σ y hy).b),
    (X.res hz).obj ((σ y hy).s e he) =
      (σ z (hz.trans hy)).s ((E.res hz).obj e) ((fib_res p hz he).trans (bc y z hy hz))
  vc : ∀ (y z : P) (hy : y ≤ x) (hz : z ≤ y) {e e' : E.obj (op y)} (u : e ⟶ e')
    (hu : (p.app (op y)).IsHomLift (𝟙 (σ y hy).b) u),
    HEq ((X.res hz).map ((σ y hy).vm u hu))
      ((σ z (hz.trans hy)).vm ((E.res hz).map u) (vert_res p hz (bc y z hy hz) u hu))

variable {p q} [∀ y : Pᵒᵖ, (p.app y).IsPreFibered]

/-- A morphism of `(Π_p q)(x)`: a compatible family of morphisms of sections. -/
structure DPiHom {x : P} (σ τ : DPiObj p q x) where
  /-- The morphism of sections at each `y ≤ x`. -/
  θ : ∀ (y : P) (hy : y ≤ x), σ.σ y hy ⟶ τ.σ y hy
  βc : ∀ (y z : P) (hy : y ≤ x) (hz : z ≤ y), HEq ((B.res hz).map (θ y hy).β) (θ z (hz.trans hy)).β
  θc : ∀ (y z : P) (hy : y ≤ x) (hz : z ≤ y) {e e' : E.obj (op y)} (φ : e ⟶ e')
    (hφ : (p.app (op y)).IsHomLift (θ y hy).β φ),
    HEq ((X.res hz).map ((θ y hy).th φ hφ))
      ((θ z (hz.trans hy)).th ((E.res hz).map φ)
        (lift_res p hz _ _ (σ.bc y z hy hz) (τ.bc y z hy hz) (βc y z hy hz) φ hφ))

@[ext] lemma DPiHom.ext' {x : P} {σ τ : DPiObj p q x} {f g : DPiHom σ τ}
    (h : f.θ = g.θ) : f = g := by
  cases f; cases g; subst h; rfl

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
lemma DPiObj.ext' {x : P} {σ τ : DPiObj p q x} (h : σ.σ = τ.σ) : σ = τ := by
  cases σ; cases τ; subst h; rfl

lemma DPiHom.heq_of {x : P} {σ τ σ' τ' : DPiObj p q x} (hσ : σ = σ') (hτ : τ = τ')
    {f : DPiHom σ τ} {g : DPiHom σ' τ'} (h : ∀ y hy, HEq (f.θ y hy) (g.θ y hy)) : HEq f g := by
  subst hσ hτ
  exact heq_of_eq (DPiHom.ext' (funext fun y => funext fun hy => eq_of_heq (h y hy)))

lemma DPiHom.θ_heq {x : P} {σ τ σ' τ' : DPiObj p q x} (hσ : σ = σ') (hτ : τ = τ')
    {f : DPiHom σ τ} {g : DPiHom σ' τ'} (h : HEq f g) (y : P) (hy : y ≤ x) :
    HEq (f.θ y hy) (g.θ y hy) := by
  subst hσ hτ; cases h; rfl

/-- The identity of `(Π_p q)(x)`. -/
noncomputable def DPiHom.id {x : P} (σ : DPiObj p q x) : DPiHom σ σ where
  θ y hy := 𝟙 (σ.σ y hy)
  βc y z hy hz := by
    change HEq ((B.res hz).map (𝟙 (σ.σ y hy).b)) (𝟙 (σ.σ z (hz.trans hy)).b)
    rw [CategoryTheory.Functor.map_id]
    exact heq_id_of_eq (σ.bc y z hy hz)
  θc y z hy hz {e e'} φ hφ := σ.vc y z hy hz φ hφ

/-- Composition in `(Π_p q)(x)`: levelwise; compatibility follows from the independence of the
factorization at both levels (a restricted factorization is a factorization). -/
noncomputable def DPiHom.comp {x : P} {σ τ υ : DPiObj p q x} (f : DPiHom σ τ) (g : DPiHom τ υ) :
    DPiHom σ υ where
  θ y hy := f.θ y hy ≫ g.θ y hy
  βc y z hy hz := by
    change HEq ((B.res hz).map ((f.θ y hy).β ≫ (g.θ y hy).β))
      ((f.θ z (hz.trans hy)).β ≫ (g.θ z (hz.trans hy)).β)
    rw [CategoryTheory.Functor.map_comp]
    exact heq_comp (σ.bc y z hy hz) (τ.bc y z hy hz) (υ.bc y z hy hz) (f.βc y z hy hz)
      (g.βc y z hy hz)
  θc y z hy hz {e e'} φ hφ := by
    have i₀ : (p.app (op y)).IsHomLift ((f.θ y hy).β ≫ (g.θ y hy).β) φ := hφ
    obtain ⟨m, φ₁, φ₂, h₁, h₂, rfl⟩ :=
      PiHom.exists_fac (p := p.app (op y)) (f.θ y hy).β (g.θ y hy).β φ
    have l₁ := lift_res p hz _ _ (σ.bc y z hy hz) (τ.bc y z hy hz) (f.βc y z hy hz) φ₁ h₁
    have l₂ := lift_res p hz _ _ (τ.bc y z hy hz) (υ.bc y z hy hz) (g.βc y z hy hz) φ₂ h₂
    have i₁ : (p.app (op z)).IsHomLift ((f.θ z (hz.trans hy)).β ≫ (g.θ z (hz.trans hy)).β)
        ((E.res hz).map (φ₁ ≫ φ₂)) := by
      rw [CategoryTheory.Functor.map_comp]
      exact IsHomLift.comp _ _ _ _ _
    have eL : (f.θ y hy ≫ g.θ y hy).th (φ₁ ≫ φ₂) hφ = (f.θ y hy).th φ₁ h₁ ≫ (g.θ y hy).th φ₂ h₂ :=
      PiHom.compθ_fac (f.θ y hy) (g.θ y hy) φ₁ φ₂ (φ₁ ≫ φ₂) rfl
    have eR : (f.θ z (hz.trans hy) ≫ g.θ z (hz.trans hy)).th ((E.res hz).map (φ₁ ≫ φ₂)) i₁ =
        (f.θ z (hz.trans hy)).th ((E.res hz).map φ₁) l₁ ≫
          (g.θ z (hz.trans hy)).th ((E.res hz).map φ₂) l₂ :=
      PiHom.compθ_fac (f.θ z (hz.trans hy)) (g.θ z (hz.trans hy)) _ _ _
        (CategoryTheory.Functor.map_comp _ _ _).symm
    rw [eL, eR, CategoryTheory.Functor.map_comp (X.res hz)]
    exact heq_comp (σ.sc y z hy hz e _) (τ.sc y z hy hz m _) (υ.sc y z hy hz e' _)
      (f.θc y z hy hz φ₁ h₁) (g.θc y z hy hz φ₂ h₂)

/-- The inverse in `(Π_p q)(x)`: levelwise. -/
noncomputable def DPiHom.inv {x : P} {σ τ : DPiObj p q x} (f : DPiHom σ τ) : DPiHom τ σ where
  θ y hy := Groupoid.inv (f.θ y hy)
  βc y z hy hz := by
    change HEq ((B.res hz).map (CategoryTheory.inv (f.θ y hy).β))
      (CategoryTheory.inv (f.θ z (hz.trans hy)).β)
    rw [CategoryTheory.Functor.map_inv]
    exact heq_inv (σ.bc y z hy hz) (τ.bc y z hy hz) (f.βc y z hy hz)
  θc y z hy hz {e e'} ψ hψ := by
    have hψ' : (p.app (op y)).IsHomLift (CategoryTheory.inv (f.θ y hy).β) ψ := hψ
    have i₁ : (p.app (op y)).IsHomLift (f.θ y hy).β (CategoryTheory.inv ψ) :=
      isHomLift_inv_of _ _ ψ
    have hb : HEq ((B.res hz).map (CategoryTheory.inv (f.θ y hy).β))
        (CategoryTheory.inv (f.θ z (hz.trans hy)).β) := by
      rw [CategoryTheory.Functor.map_inv]
      exact heq_inv (σ.bc y z hy hz) (τ.bc y z hy hz) (f.βc y z hy hz)
    have l₀ := lift_res p hz _ _ (τ.bc y z hy hz) (σ.bc y z hy hz) hb ψ hψ'
    have i₂ : (p.app (op z)).IsHomLift (f.θ z (hz.trans hy)).β
        (CategoryTheory.inv ((E.res hz).map ψ)) := isHomLift_inv_of _ _ _
    have l₃ := lift_res p hz _ _ (σ.bc y z hy hz) (τ.bc y z hy hz) (f.βc y z hy hz) _ i₁
    have key := f.θc y z hy hz (CategoryTheory.inv ψ) i₁
    have e₂ : (f.θ z (hz.trans hy)).th ((E.res hz).map (CategoryTheory.inv ψ))
        (lift_res p hz _ _ (σ.bc y z hy hz) (τ.bc y z hy hz) (f.βc y z hy hz) _ i₁) =
        (f.θ z (hz.trans hy)).th (CategoryTheory.inv ((E.res hz).map ψ)) i₂ :=
      PiHom.θ_congr _ (CategoryTheory.Functor.map_inv _ _)
    change HEq ((X.res hz).map (CategoryTheory.inv ((f.θ y hy).th (CategoryTheory.inv ψ) i₁)))
      (CategoryTheory.inv ((f.θ z (hz.trans hy)).th (CategoryTheory.inv ((E.res hz).map ψ)) i₂))
    rw [CategoryTheory.Functor.map_inv]
    exact heq_inv (σ.sc y z hy hz e' _) (τ.sc y z hy hz e _) (key.trans (heq_of_eq e₂))

/-- **`(Π_p q)(x)` is a groupoid.** -/
noncomputable instance (x : P) : Groupoid.{w} (DPiObj p q x) where
  Hom := DPiHom
  id := DPiHom.id
  comp := DPiHom.comp
  id_comp _ := DPiHom.ext' (funext fun _ => funext fun _ => Category.id_comp _)
  comp_id _ := DPiHom.ext' (funext fun _ => funext fun _ => Category.comp_id _)
  assoc _ _ _ := DPiHom.ext' (funext fun _ => funext fun _ => Category.assoc _ _ _)
  inv f := DPiHom.inv f
  inv_comp _ := DPiHom.ext' (funext fun _ => funext fun _ => Groupoid.inv_comp _)
  comp_inv _ := DPiHom.ext' (funext fun _ => funext fun _ => Groupoid.comp_inv _)

@[simp] lemma DPiObj.id_θ {x : P} (σ : DPiObj p q x) (y : P) (hy : y ≤ x) :
    (𝟙 σ : σ ⟶ σ).θ y hy = 𝟙 (σ.σ y hy) := rfl

@[simp] lemma DPiObj.comp_θ {x : P} {σ τ υ : DPiObj p q x} (f : σ ⟶ τ) (g : τ ⟶ υ) (y : P)
    (hy : y ≤ x) : (f ≫ g).θ y hy = f.θ y hy ≫ g.θ y hy := rfl

/-! ## The diagram `Π_p q` and its projection -/

/-- Restriction `(Π_p q)(x) ⥤ (Π_p q)(x')` along `x' ≤ x`: forget the indices outside `↓x'`. -/
noncomputable def dpiRes {x x' : P} (h : x' ≤ x) : DPiObj p q x ⥤ DPiObj p q x' where
  obj σ := ⟨fun y hy => σ.σ y (hy.trans h), fun y z hy hz => σ.bc y z (hy.trans h) hz,
    fun y z hy hz e he => σ.sc y z (hy.trans h) hz e he,
    fun y z hy hz _ _ u hu => σ.vc y z (hy.trans h) hz u hu⟩
  map f := ⟨fun y hy => f.θ y (hy.trans h), fun y z hy hz => f.βc y z (hy.trans h) hz,
    fun y z hy hz _ _ φ hφ => f.θc y z (hy.trans h) hz φ hφ⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (p q) in
/-- **`Π_p q` over the network**: the diagram of compatible families of sections. Its restrictions
are strictly functorial by definition. -/
noncomputable def dpiDiag : GDiag P where
  obj x := Grpd.of (DPiObj p q (unop x))
  map h := dpiRes (leOfHom h.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The top component of a family: `(Π_p q)(x) ⥤ Π_{p_x} q_x`. -/
noncomputable def dpiTop (x : P) : DPiObj p q x ⥤ PiObj (p.app (op x)) (q.app (op x)) where
  obj σ := σ.σ x le_rfl
  map f := f.θ x le_rfl
  map_id _ := rfl
  map_comp _ _ := rfl

variable (p q) in
/-- The projection `Π_p q ⟶ B`: the base point of the top section. -/
noncomputable def dpiProj : dpiDiag p q ⟶ B where
  app x := dpiTop (unop x) ⋙ piProj
  naturality {x x'} h := Functor.hext
    (fun σ => (σ.bc (unop x) (unop x') le_rfl (leOfHom h.unop)).symm)
    (fun _ _ f => (f.βc (unop x) (unop x') le_rfl (leOfHom h.unop)).symm)

/-! ## Evaluation -/

/-- A morphism of `(Π_p q) ×_B E` at `x` lifts the top base arrow. -/
lemma dpb_isHomLift {x : Pᵒᵖ} {a b : Pb (p.app x) ((dpiProj p q).app x)} (u : a ⟶ b) :
    (p.app x).IsHomLift (u.fst.θ (unop x) le_rfl).β u.snd :=
  pb_isHomLift ((piMap (dpiTop (p := p) (q := q) (unop x)) rfl).map u)

variable (p q) in
/-- **Evaluation** `(Π_p q) ×_B E ⟶ X`: at each level, the top section evaluated at a point. -/
noncomputable def dpiEv : pbDiag p (dpiProj p q) ⟶ X where
  app x := piMap (dpiTop (p := p) (q := q) (unop x)) rfl ⋙ piEv
  naturality {x x'} h := Functor.hext
    (fun a => (a.a.sc (unop x) (unop x') le_rfl (leOfHom h.unop) a.e a.h.symm).symm)
    (fun _ _ u => (u.fst.θc (unop x) (unop x') le_rfl (leOfHom h.unop) u.snd
      (dpb_isHomLift u)).symm)

variable (p q) in
/-- Evaluation lies over `E`. -/
theorem dpiEv_over : dpiEv p q ≫ q = pbDiagSnd p (dpiProj p q) :=
  NatTrans.ext (funext fun x => by
    change (piMap (dpiTop (p := p) (q := q) (unop x)) rfl ⋙ piEv) ⋙ q.app x = pbSnd
    rw [Functor.assoc, piEv_over]
    rfl)

end DPi

lemma heq_map' {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b a' b' : C} (ha : a = a')
    (hb : b = b') {m : a ⟶ b} {m' : a' ⟶ b'} (h : HEq m m') : HEq (F.map m) (F.map m') := by
  subst ha hb; cases h; rfl

lemma pbHom_heq {E₀ B₀ A₀ : Type w} [Groupoid.{w} E₀] [Groupoid.{w} B₀] [Groupoid.{w} A₀]
    {p₀ : E₀ ⥤ B₀} {f₀ : A₀ ⥤ B₀} {a b a' b' : Pb p₀ f₀} (ha : a = a') (hb : b = b') {m : a ⟶ b}
    {m' : a' ⟶ b'} (h1 : HEq m.fst m'.fst) (h2 : HEq m.snd m'.snd) : HEq m m' := by
  subst ha hb
  exact heq_of_eq (Pb.hom_ext (eq_of_heq h1) (eq_of_heq h2))

/-! ## Abstraction -/

section Lam

variable {E B X Z : GDiag P} {p : E ⟶ B} {q : X ⟶ E} [∀ y : Pᵒᵖ, (p.app y).IsPreFibered]
  {z : Z ⟶ B} (G : pbDiag p z ⟶ X) (hG : G ≫ q = pbDiagSnd p z)

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
include hG in
lemma hG_at (y : P) : G.app (op y) ⋙ q.app (op y) = pbSnd :=
  congrArg (fun t => NatTrans.app t (op y)) hG

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
/-- The naturality of `G`, on objects. -/
lemma G_obj_res {y z' : P} (hz : z' ≤ y) (a : Pb (p.app (op y)) (z.app (op y))) :
    (X.res hz).obj ((G.app (op y)).obj a) =
      (G.app (op z')).obj ((pbRes p z (homOfLE hz).op).obj a) :=
  (Functor.congr_obj (G.naturality (homOfLE hz).op) a).symm

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
/-- The naturality of `G`, on arrows. -/
lemma G_map_res {y z' : P} (hz : z' ≤ y) {a a' : Pb (p.app (op y)) (z.app (op y))} (m : a ⟶ a') :
    HEq ((X.res hz).map ((G.app (op y)).map m))
      ((G.app (op z')).map ((pbRes p z (homOfLE hz).op).map m)) := by
  have := Functor.congr_hom (G.naturality (homOfLE hz).op) m
  exact ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj (G.naturality (homOfLE hz).op) a)
    (Functor.congr_obj (G.naturality (homOfLE hz).op) a')).1 this).symm

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
lemma z_obj_res {x y z' : P} (hy : y ≤ x) (hz : z' ≤ y) (c : Z.obj (op x)) :
    (B.res hz).obj ((z.app (op y)).obj ((Z.res hy).obj c)) =
      (z.app (op z')).obj ((Z.res (hz.trans hy)).obj c) :=
  (Functor.congr_obj (z.naturality (homOfLE hz).op) _).symm.trans
    (congrArg (z.app (op z')).obj (Functor.congr_obj (Z.res_comp hy hz) c))

/-- The object part of `λ G` at `x`: the family of the levelwise abstractions. -/
noncomputable def dpiLamObj (x : P) (c : Z.obj (op x)) : DPiObj p q x where
  σ y hy := piLamObj (G.app (op y)) (hG_at G hG y) ((Z.res hy).obj c)
  bc y z' hy hz := z_obj_res hy hz c
  sc y z' hy hz e he := (G_obj_res G hz ⟨_, e, he.symm⟩).trans
    (congrArg (G.app (op z')).obj (Pb.ext' (Functor.congr_obj (Z.res_comp hy hz) c) rfl))
  vc y z' hy hz _ _ u hu := by
    have hc := Functor.congr_obj (Z.res_comp hy hz) c
    refine (G_map_res G hz _).trans ?_
    change HEq ((G.app (op z')).map _) ((G.app (op z')).map _)
    refine heq_map' (G.app (op z')) ?_ ?_ ?_
    · exact Pb.ext' hc rfl
    · exact Pb.ext' hc rfl
    refine pbHom_heq ?_ ?_ ?_ HEq.rfl
    · exact Pb.ext' hc rfl
    · exact Pb.ext' hc rfl
    change HEq ((Z.res hz).map (𝟙 ((Z.res hy).obj c))) (𝟙 ((Z.res (hz.trans hy)).obj c))
    rw [CategoryTheory.Functor.map_id]
    exact heq_id_of_eq hc

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
/-- Restriction is functorial in the context, up to `HEq`. -/
lemma Z_map_res {x y z' : P} (hy : y ≤ x) (hz : z' ≤ y) {c c' : Z.obj (op x)} (ζ : c ⟶ c') :
    HEq ((Z.res hz).map ((Z.res hy).map ζ)) ((Z.res (hz.trans hy)).map ζ) :=
  (conj_eqToHom_iff_heq _ _ (Functor.congr_obj (Z.res_comp hy hz) c)
    (Functor.congr_obj (Z.res_comp hy hz) c')).1 (Functor.congr_hom (Z.res_comp hy hz) ζ)

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
lemma z_map_res {x y z' : P} (hy : y ≤ x) (hz : z' ≤ y) {c c' : Z.obj (op x)} (ζ : c ⟶ c') :
    HEq ((B.res hz).map ((z.app (op y)).map ((Z.res hy).map ζ)))
      ((z.app (op z')).map ((Z.res (hz.trans hy)).map ζ)) := by
  have e1 := ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj (z.naturality (homOfLE hz).op) _)
    (Functor.congr_obj (z.naturality (homOfLE hz).op) _)).1
      (Functor.congr_hom (z.naturality (homOfLE hz).op) ((Z.res hy).map ζ))).symm
  refine e1.trans (heq_map' (z.app (op z')) ?_ ?_ (Z_map_res hy hz ζ))
  · exact Functor.congr_obj (Z.res_comp hy hz) c
  · exact Functor.congr_obj (Z.res_comp hy hz) c'

/-- The morphism part of `λ G` at `x`. -/
noncomputable def dpiLamMap (x : P) {c c' : Z.obj (op x)} (ζ : c ⟶ c') :
    dpiLamObj G hG x c ⟶ dpiLamObj G hG x c' where
  θ y hy := piLamMap (G.app (op y)) (hG_at G hG y) ((Z.res hy).map ζ)
  βc y z' hy hz := z_map_res hy hz ζ
  θc y z' hy hz _ _ φ hφ := by
    have hc := Functor.congr_obj (Z.res_comp hy hz) c
    have hc' := Functor.congr_obj (Z.res_comp hy hz) c'
    refine (G_map_res G hz _).trans ?_
    change HEq ((G.app (op z')).map _) ((G.app (op z')).map _)
    refine heq_map' (G.app (op z')) ?_ ?_ ?_
    · exact Pb.ext' hc rfl
    · exact Pb.ext' hc' rfl
    refine pbHom_heq ?_ ?_ ?_ HEq.rfl
    · exact Pb.ext' hc rfl
    · exact Pb.ext' hc' rfl
    exact Z_map_res hy hz ζ

/-- `λ G` at `x`, as a functor. -/
noncomputable def dpiLamAt (x : P) : Z.obj (op x) ⥤ DPiObj p q x where
  obj c := dpiLamObj G hG x c
  map ζ := dpiLamMap G hG x ζ
  map_id c := DPiHom.ext' (funext fun y => funext fun hy =>
    (Z.res hy ⋙ piLam (G.app (op y)) (hG_at G hG y)).map_id c)
  map_comp ζ ζ' := DPiHom.ext' (funext fun y => funext fun hy =>
    (Z.res hy ⋙ piLam (G.app (op y)) (hG_at G hG y)).map_comp ζ ζ')

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
lemma piLamMap_heq {y : P} {c₁ c₁' c₂ c₂' : Z.obj (op y)} (h : c₁ = c₂) (h' : c₁' = c₂')
    {ζ₁ : c₁ ⟶ c₁'} {ζ₂ : c₂ ⟶ c₂'} (hζ : HEq ζ₁ ζ₂) :
    HEq (piLamMap (G.app (op y)) (hG_at G hG y) ζ₁)
        (piLamMap (G.app (op y)) (hG_at G hG y) ζ₂) := by
  subst h h'; cases hζ; rfl

lemma dpiLam_obj_res {x x' : P} (hle : x' ≤ x) (c : Z.obj (op x)) :
    dpiLamObj G hG x' ((Z.res hle).obj c) = (dpiRes hle).obj (dpiLamObj G hG x c) :=
  DPiObj.ext' (funext fun y => funext fun hy =>
    congrArg (piLamObj (G.app (op y)) (hG_at G hG y)) (Functor.congr_obj (Z.res_comp hle hy) c))

variable (p q) in
/-- **Abstraction** over the network: `λ G : Z ⟶ Π_p q`. -/
noncomputable def dpiLam : Z ⟶ dpiDiag p q where
  app x := dpiLamAt G hG (unop x)
  naturality _ _ h := Functor.hext (fun c => dpiLam_obj_res G hG (leOfHom h.unop) c)
    (fun c c' ζ => DPiHom.heq_of (dpiLam_obj_res G hG (leOfHom h.unop) c)
      (dpiLam_obj_res G hG (leOfHom h.unop) c') (fun _ hy =>
        piLamMap_heq G hG (Functor.congr_obj (Z.res_comp (leOfHom h.unop) hy) c)
          (Functor.congr_obj (Z.res_comp (leOfHom h.unop) hy) c')
          (Z_map_res (leOfHom h.unop) hy ζ)))

/-- `λ G` lies over `z`. -/
theorem dpiLam_proj : dpiLam p q G hG ≫ dpiProj p q = z :=
  NatTrans.ext (funext fun x => Functor.hext
    (fun c => congrArg (z.app x).obj (Functor.congr_obj (Z.res_refl (unop x)) c))
    (fun c c' ζ => heq_map' (z.app x) (Functor.congr_obj (Z.res_refl (unop x)) c)
      (Functor.congr_obj (Z.res_refl (unop x)) c')
      ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj (Z.res_refl (unop x)) c)
        (Functor.congr_obj (Z.res_refl (unop x)) c')).1
          (Functor.congr_hom (Z.res_refl (unop x)) ζ))))

lemma dpiLam_w : (pbDiagFst p z ≫ dpiLam p q G hG) ≫ dpiProj p q = pbDiagSnd p z ≫ p := by
  rw [Category.assoc, dpiLam_proj, pbDiag_comm]

/-- **β-rule over the network**: evaluating an abstraction gives back `G`. -/
theorem dpiEv_lam :
    pbDiagLift (pbDiagFst p z ≫ dpiLam p q G hG) (pbDiagSnd p z) (dpiLam_w G hG) ≫ dpiEv p q = G :=
  NatTrans.ext (funext fun x => Functor.hext
    (fun a => congrArg (G.app x).obj (Pb.ext' (Functor.congr_obj (Z.res_refl (unop x)) a.a) rfl))
    (fun a a' m => by
      have hc := Functor.congr_obj (Z.res_refl (unop x)) a.a
      have hc' := Functor.congr_obj (Z.res_refl (unop x)) a'.a
      change HEq ((G.app x).map _) ((G.app x).map _)
      refine heq_map' (G.app x) ?_ ?_ ?_
      · exact Pb.ext' hc rfl
      · exact Pb.ext' hc' rfl
      refine pbHom_heq ?_ ?_ ?_ HEq.rfl
      · exact Pb.ext' hc rfl
      · exact Pb.ext' hc' rfl
      exact (conj_eqToHom_iff_heq _ _ hc hc').1 (Functor.congr_hom (Z.res_refl (unop x)) m.fst)))

end Lam

section Eta

variable {E B X Z : GDiag P} {p : E ⟶ B} {q : X ⟶ E} [∀ y : Pᵒᵖ, (p.app y).IsPreFibered]
  (H : Z ⟶ dpiDiag p q)

lemma dpiEta_w : (pbDiagFst p (H ≫ dpiProj p q) ≫ H) ≫ dpiProj p q =
    pbDiagSnd p (H ≫ dpiProj p q) ≫ p := by
  rw [Category.assoc]
  exact pbDiag_comm p (H ≫ dpiProj p q)

/-- The evaluation of `H`: `(H ×_B E) ≫ ev`. -/
noncomputable abbrev dpiEvOf : pbDiag p (H ≫ dpiProj p q) ⟶ X :=
  pbDiagLift (pbDiagFst p (H ≫ dpiProj p q) ≫ H) (pbDiagSnd p _) (dpiEta_w H) ≫ dpiEv p q

lemma dpiEvOf_over : dpiEvOf H ≫ q = pbDiagSnd p (H ≫ dpiProj p q) := by
  rw [Category.assoc, dpiEv_over]
  rfl

lemma dpiEta_obj (x : P) (c : Z.obj (op x)) :
    dpiLamObj (dpiEvOf H) (dpiEvOf_over H) x c = (H.app (op x)).obj c :=
  DPiObj.ext' (funext fun y => funext fun hy =>
    (piLam_ev_obj (H.app (op y) ⋙ dpiTop y) ((Z.res hy).obj c)).trans
      (congrArg (fun σ => DPiObj.σ σ y le_rfl)
          (Functor.congr_obj (H.naturality (homOfLE hy).op) c)))

/-- **η-rule over the network**: every `H : Z ⟶ Π_p q` is the abstraction of its evaluation. With
the β-rule, evaluation is a universal arrow from the pullback `p^★` to `q` in diagrams over the
poset: `Π_p q` is the right adjoint of `p^★` there too. -/
theorem dpiLam_ev : dpiLam p q (dpiEvOf H) (dpiEvOf_over H) = H :=
  NatTrans.ext (funext fun x => Functor.hext (fun c => dpiEta_obj H (unop x) c)
    (fun c c' ζ => DPiHom.heq_of (dpiEta_obj H (unop x) c) (dpiEta_obj H (unop x) c')
      (fun y hy => by
        have h1 := (conj_eqToHom_iff_heq _ _
          (Functor.congr_obj (piLam_ev (H.app (op y) ⋙ dpiTop y)) ((Z.res hy).obj c))
          (Functor.congr_obj (piLam_ev (H.app (op y) ⋙ dpiTop y)) ((Z.res hy).obj c'))).1
          (Functor.congr_hom (piLam_ev (H.app (op y) ⋙ dpiTop y)) ((Z.res hy).map ζ))
        have h2 := (conj_eqToHom_iff_heq _ _
          (Functor.congr_obj (H.naturality (homOfLE hy).op) c)
          (Functor.congr_obj (H.naturality (homOfLE hy).op) c')).1
          (Functor.congr_hom (H.naturality (homOfLE hy).op) ζ)
        exact h1.trans (DPiHom.θ_heq (Functor.congr_obj (H.naturality (homOfLE hy).op) c)
          (Functor.congr_obj (H.naturality (homOfLE hy).op) c') h2 y le_rfl))))

/-- **Universal property of evaluation over the network** (uniqueness). -/
theorem dpiLam_unique (G : pbDiag p (H ≫ dpiProj p q) ⟶ X) (hG : G ≫ q = pbDiagSnd p _)
    (h : dpiEvOf H = G) : H = dpiLam p q G hG := by
  subst h
  exact (dpiLam_ev H).symm

end Eta

end GroupoidModel
