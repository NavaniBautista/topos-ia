/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Backprop

/-!
# The functioning of a network is a presheaf on its site

A network is a graph `G : Γ` with, at every layer `b`, a space of activities `E b`, a space of
weights `W b` and a layer map `f b : W b → (activities of the predecessors) → E b`.
Belfiore–Bennequin (§1.2–1.3) want the activities to form a presheaf `X^w` on the site of the
network, whose global sections are the forward passes. Their description of `X^w` at a fork (the
product of the activities of the tips) is not functorial when two tips are comparable
(`Γ.product_not_functorial`, `ToposIA.Errata`). The right object is the presheaf of **local forward
passes**:

* `Loc f w y`: families of activities on the layers below `y` that satisfy the layer equation at
  every layer whose inputs all lie below `y` (the layers at the top of `↓y` are free). At a tang it
  injects into the compatible families of the tips (`Loc.ext_tang`) but is in general smaller than
  that limit: it also imposes the equations of tips computed from other tips
  (`TipNet.tang_not_limit`). At an ordinary layer it is determined by the activity of the layer
  (`Loc.ext_layer`).
* `Xw f w : (X G)ᵒᵖ ⥤ Type` restricts families; functoriality is definitional.

Main results.

* `sectionsEquiv`: the global sections of `X^w` are exactly the families satisfying every layer
  equation;
* `section_input_unique`: given the input activities there is exactly one global section (the
  forward pass);
* `fwd_section`: the forward pass of `ToposIA.Backprop`, the one Lemma 1.1 differentiates, is the
  global section of `X^w` with `fwd` at the inputs;
* `activitySheaf`: by Prop. 1.1 (iii) `X^w` extends uniquely to a sheaf on the site `(C, J)`, so the
  functioning lives in the topos of the network.
-/

open CategoryTheory Opposite Relation

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b)

/-! ## Sections with prescribed inputs (BB §1.2–1.3) -/

section Sections

variable (ε : ∀ b, (∀ b', ¬ G.adj b' b) → E b)

open Classical in
/-- `ξ` is a section of `X^w` inducing the input activities `ε`: inputs carry `ε`, every other layer
is the image of its incoming layers. -/
def IsSection (ξ : ∀ b, E b) : Prop :=
  ∀ b, ξ b = if h : ∀ b', ¬ G.adj b' b then ε b h else f b (w b) fun b' => ξ b'.1

/-- **§1.2–1.3**: given the input activities, the functioning has exactly one section. -/
theorem section_existsUnique : ∃! ξ : ∀ b, E b, IsSection f w ε ξ := by
  classical
  refine ⟨G.wf.fix fun b rec => if h : ∀ b', ¬ G.adj b' b then ε b h
      else f b (w b) fun b' => rec b'.1 b'.2, fun b => G.wf.fix_eq _ _, fun ξ hξ => ?_⟩
  funext b
  induction b using G.wf.induction with
  | _ b ih =>
    rw [hξ b, G.wf.fix_eq]
    split_ifs
    · rfl
    · exact congrArg _ (funext fun b' => ih b'.1 b'.2)

end Sections

/-! ## The presheaf of local forward passes -/

/-- The point of `X` of an ordinary layer. -/
abbrev lpt (b : G.V) : X G := ⟨.orig b, by simp⟩

/-- The layers below a point `y` of `X`. -/
abbrev Lay (y : X G) : Type := {b : G.V // lpt b ≤ y}

/-- Layer `b` is computed inside `↓y`: it is not an input and all its predecessors lie below `y`. -/
def Inner (y : X G) (b : G.V) : Prop := ¬ Input b ∧ ∀ b', G.adj b' b → lpt b' ≤ y

/-- **Local forward passes** on `↓y`: activities on the layers below `y`, satisfying the layer
equation at every layer computed inside `↓y`. -/
def Loc (y : X G) : Type :=
  {ξ : ∀ b : Lay y, E b.1 //
    ∀ (b : Lay y) (h : Inner y b.1), ξ b = f b.1 (w b.1) fun b' => ξ ⟨b'.1, h.2 b'.1 b'.2⟩}

variable {f w}

/-- Restriction of a local forward pass along `x ≤ y`. -/
def Loc.res {x y : X G} (hxy : x ≤ y) (s : Loc f w y) : Loc f w x :=
  ⟨fun b => s.1 ⟨b.1, b.2.trans hxy⟩, fun b h =>
    s.2 ⟨b.1, b.2.trans hxy⟩ ⟨h.1, fun b' e => (h.2 b' e).trans hxy⟩⟩

@[simp] lemma Loc.res_apply {x y : X G} (hxy : x ≤ y) (s : Loc f w y) (b : Lay x) :
    (s.res hxy).1 b = s.1 ⟨b.1, b.2.trans hxy⟩ := rfl

variable (f w) in
/-- **The functioning presheaf** `X^w : Xᵒᵖ ⥤ Type`. -/
def Xw : (X G)ᵒᵖ ⥤ Type where
  obj y := Loc f w y.unop
  map {y x} h := ↾ fun s => Loc.res (leOfHom h.unop) s

/-! ## Global sections are forward passes -/

variable (f w) in
/-- A family of activities satisfying the layer equation at every non-input layer. -/
def GlobalEq (ξ : ∀ b, E b) : Prop := ∀ b, ¬ Input b → ξ b = f b (w b) fun b' => ξ b'.1

lemma lpt_le_tang {a : G.V} (h : Conv a) : lpt a ≤ ⟨.tang a h, by simp⟩ := .single rfl

lemma tip_le_tang {a x : G.V} (h : Conv a) (e : G.adj x a) : lpt x ≤ ⟨.tang a h, by simp⟩ :=
  (tine_le h e).trans (.single rfl)

lemma pred_unique {b c c' : G.V} (hb : ¬ Conv b) (e : G.adj c b) (e' : G.adj c' b) : c = c' := by
  unfold Conv at hb
  have : (Finset.univ.filter (G.adj · b)).card ≤ 1 := not_lt.1 hb
  exact Finset.card_le_one.1 this c (by simpa using e) c' (by simpa using e')

lemma lpt_le_pred {b c : G.V} (hb : ¬ Conv b) (e : G.adj c b) : lpt b ≤ lpt c := .single ⟨e, hb⟩

/-- Below an ordinary layer `c` there is `c` itself, and what lies below its non-convergent
successors. -/
lemma le_lpt_cases {b c : G.V} (h : lpt b ≤ lpt c) :
    b = c ∨ ∃ d, G.adj c d ∧ ¬ Conv d ∧ lpt b ≤ lpt d := by
  rcases (show Fork.Reach (.orig c) (.orig b) from h).cases_head with h' | ⟨u, e, p⟩
  · cases h'; exact .inl rfl
  · cases u with
    | orig d =>
      have e' : G.adj c d ∧ ¬ Conv d := by simpa [Fork.Adj] using e
      exact .inr ⟨d, e'.1, e'.2, p⟩
    | _ => simp [Fork.Adj] at e

/-- A layer without non-convergent successors has only itself below it. -/
lemma eq_of_le_lpt {b c : G.V} (hc : ∀ d, ¬ (G.adj c d ∧ ¬ Conv d)) (h : lpt b ≤ lpt c) : b = c :=
  (le_lpt_cases h).resolve_right fun ⟨d, e, hd, _⟩ => hc d ⟨e, hd⟩

/-- Every non-input layer is computed inside `↓y` for some point `y` above it: its tang if it is
convergent, its unique predecessor otherwise. -/
lemma exists_inner {b : G.V} (hb : ¬ Input b) : ∃ y : X G, lpt b ≤ y ∧ Inner y b := by
  by_cases hc : Conv b
  · exact ⟨_, lpt_le_tang hc, hb, fun b' e => tip_le_tang hc e⟩
  · obtain ⟨c, e⟩ : ∃ c, G.adj c b := by simpa [Input] using hb
    exact ⟨lpt c, lpt_le_pred hc e, hb, fun b' e' => (pred_unique hc e' e) ▸ le_rfl⟩

/-- The value of a global section at a layer. -/
def val (s : (Xw f w).sections) (b : G.V) : E b := (s.1 (op (lpt b))).1 ⟨b, le_rfl⟩

/-- Compatibility: reading the value of `b` at any point above `b` gives `val s b`. -/
lemma val_eq (s : (Xw f w).sections) {y : X G} (b : Lay y) : (s.1 (op y)).1 b = val s b.1 := by
  have := s.2 (homOfLE b.2).op
  rw [val, ← this]
  rfl

lemma globalEq_val (s : (Xw f w).sections) : GlobalEq f w (val s) := by
  intro b hb
  obtain ⟨y, hby, hin⟩ := exists_inner (G := G) hb
  have h := (s.1 (op y)).2 ⟨b, hby⟩ hin
  rw [val_eq s ⟨b, hby⟩] at h
  rw [h]
  exact congrArg _ (funext fun b' => val_eq s _)

variable (f w) in
/-- **The global sections of `X^w` are exactly the forward passes**: families of activities that
satisfy the layer equation at every non-input layer. -/
def sectionsEquiv : (Xw f w).sections ≃ {ξ : ∀ b, E b // GlobalEq f w ξ} where
  toFun s := ⟨val s, globalEq_val s⟩
  invFun ξ := ⟨fun _ => ⟨fun b => ξ.1 b.1, fun b h => ξ.2 b.1 h.1⟩, fun _ => rfl⟩
  left_inv s := Subtype.ext (funext fun _ => Subtype.ext (funext fun b => (val_eq s b).symm))
  right_inv _ := rfl

/-- The input activities of a global section. -/
def inputs (s : (Xw f w).sections) : ∀ b, Input b → E b := fun b _ => val s b

lemma isSection_iff (ε : ∀ b, (∀ b', ¬ G.adj b' b) → E b) (ξ : ∀ b, E b) :
    IsSection f w ε ξ ↔ GlobalEq f w ξ ∧ ∀ b (h : Input b), ξ b = ε b h := by
  constructor
  · intro hs
    refine ⟨fun b hb => ?_, fun b h => ?_⟩
    · rw [hs b, dif_neg (show ¬ ∀ b', ¬ G.adj b' b from hb)]
    · rw [hs b, dif_pos (show ∀ b', ¬ G.adj b' b from h)]
  · rintro ⟨hg, hi⟩ b
    by_cases h : Input b
    · rw [dif_pos (show ∀ b', ¬ G.adj b' b from h), hi b h]
    · rw [dif_neg (show ¬ ∀ b', ¬ G.adj b' b from h), hg b h]

/-- **The forward pass is the unique global section of the functioning presheaf with the given
inputs.** -/
theorem section_input_unique (ε : ∀ b, Input b → E b) :
    ∃! s : (Xw f w).sections, inputs s = ε := by
  obtain ⟨ξ, hξ, huniq⟩ := section_existsUnique f w ε
  have hξ' := (isSection_iff (f := f) (w := w) ε ξ).1 hξ
  refine ⟨(sectionsEquiv f w).symm ⟨ξ, hξ'.1⟩, funext fun b => funext fun h => hξ'.2 b h, ?_⟩
  intro s hs
  apply (sectionsEquiv f w).injective
  rw [Equiv.apply_symm_apply]
  refine Subtype.ext
    (huniq _ ((isSection_iff (f := f) (w := w) ε _).2 ⟨globalEq_val s, fun b h => ?_⟩))
  exact congrFun (congrFun hs b) h

variable (f w) in
/-- **The activity sheaf**: by Prop. 1.1 (iii) the functioning presheaf on `X` extends uniquely to a
sheaf on the site `(C, J)` of the network; this is the object of the topos `C∼ ≃ Sh(X)` that the
network's forward computation defines. -/
noncomputable def activitySheaf : Sheaf (J G) (Type) := cor_1.inverse.obj (Xw f w)

/-- Restricting the activity sheaf to `X` gives back the functioning presheaf. -/
noncomputable def activitySheafRestrict :
    (restrict G).obj ((sheafToPresheaf (J G) (Type)).obj (activitySheaf f w)) ≅ Xw f w :=
  cor_1.counitIso.app (Xw f w)

/-! ## Backpropagation differentiates a global section -/

/-- The forward pass `fwd` of `ToposIA.Backprop` (inputs absorbed into the layer maps of the input
layers, BB §1.4) satisfies every layer equation. -/
theorem fwd_globalEq : GlobalEq f w (fwd f w) := fun b _ => fwd_eq f w b

/-- **The forward pass that Lemma 1.1 differentiates is a global section of `X^w`**: the one with
`fwd` at the inputs. So backpropagation (`lemma_1_1`) is the derivative, in the weights, of a global
section of the functioning presheaf. -/
theorem fwd_section : ∃! s : (Xw f w).sections, val s = fwd f w := by
  set ξ : {ξ : ∀ b, E b // GlobalEq f w ξ} := ⟨fwd f w, fwd_globalEq (f := f) (w := w)⟩
  have h : val ((sectionsEquiv (f := f) (w := w)).symm ξ) = fwd f w :=
    congrArg Subtype.val ((sectionsEquiv (f := f) (w := w)).apply_symm_apply ξ)
  refine ⟨_, h, fun s hs => (sectionsEquiv (f := f) (w := w)).injective (Subtype.ext ?_)⟩
  rw [Equiv.apply_symm_apply]
  exact hs

end Γ
