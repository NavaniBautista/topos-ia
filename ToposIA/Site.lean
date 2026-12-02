/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# The site of a network

A network is a finite directed acyclic graph `Γ` of layers. At every layer that receives from
several layers, Belfiore–Bennequin (§1.3) insert a **fork** `a′ → A★ → A ← a`; the resulting graph
`Γ̄` is still acyclic (`acyclic`) and is read as a poset `C` (§1.5). `X` is `C` without the stars
`A★`.

* `J`: the Grothendieck topology on `C` whose only non-trivial covers are the sieves of the tips at
  each `A★`;
* `prop_1_1_iii`, `cor_1`: sheaves on `(C, J)` are the presheaves on `X`;
* `prop_1_2`, `cor_2`: … which are the sheaves on `X` for the lower Alexandrov topology. So the
  **topos of the network** is `Sh(X)`;
* Thm 1.2 (`isMax_cases`, `isMin_cases` and converses): maximal points are inputs or tangs, minimal
  points are outputs or tips; `divergence`: the only divergences happen at tips;
* `ofEdges`: a network on `Fin n` given by its list of edges, acyclic by construction.

The poset reading is the one under which these statements hold; the functioning of the network is
built on it in `ToposIA.Functioning`.
-/

open Relation

/-- §1.1. A finite oriented graph Γ, *classical* (at most one edge between two vertices — `adj`
is a relation — and no loop) and *directed* (the path relation is a partial order). Edges go in
the direction of information, from input layers to output layers. -/
structure Γ where
  /-- The layers. -/
  V : Type
  [fin : Fintype V]
  [deq : DecidableEq V]
  /-- `adj a b`: layer `a` sends information to layer `b`. -/
  adj : V → V → Prop
  [dec : DecidableRel adj]
  no_loop : ∀ a, ¬ adj a a
  directed : ∀ a b, ReflTransGen adj a b → ReflTransGen adj b a → a = b

attribute [instance] Γ.fin Γ.deq Γ.dec

namespace Γ

variable {G : Γ}

/-- §1.3: "a layer `a` where more than one layer sends information". -/
def Conv (a : G.V) : Prop := 1 < (Finset.univ.filter (G.adj · a)).card

instance (a : G.V) : Decidable (Conv a) := by unfold Conv; infer_instance

/-- A tip: a layer `a'` sending information to a convergent layer `a`. -/
def Tip (a : G.V) : Prop := ∃ b, G.adj a b ∧ Conv b

/-- An input layer: no layer sends information to it. -/
def Input (a : G.V) : Prop := ∀ x, ¬ G.adj x a
/-- An output layer: it sends information to no layer. -/
def Output (a : G.V) : Prop := ∀ y, ¬ G.adj a y

instance (a : G.V) : Decidable (Tip a) := by unfold Tip; infer_instance
instance (a : G.V) : Decidable (Input a) := by unfold Input; infer_instance

variable (G) in
/-- Vertices of Γ̄: old layers `a`, and `A★`, `A` for each convergent `a`. -/
inductive Fork
  | orig (a : G.V)
  | star (a : G.V) (h : Conv a)
  | tang (a : G.V) (h : Conv a)

/-- Edges of Γ̄. In C = C(Γ̄) (opposite of the free category on Γ̄) the paper writes the fork as
`a' → A★`, `A★ → A`, `a → A`; Γ̄ has the reversed arrows. Edges `a' → a` into a convergent `a`
are removed, the other edges of Γ are kept. -/
def E : Fork G → Fork G → Prop
  | .orig x, .orig y => G.adj x y ∧ ¬ Conv y
  | .star a _, .orig x => G.adj x a
  | .tang a _, .star b _ => a = b
  | .tang a _, .orig b => a = b
  | _, _ => False

instance : DecidableRel (E (G := G)) := fun u v => by
  cases u <;> cases v <;> unfold E <;> infer_instance

/-- Paths in Γ̄. -/
abbrev R : Fork G → Fork G → Prop := ReflTransGen E

lemma E_irrefl (u : Fork G) : ¬ E u u := by
  cases u <;> simp only [E, not_false_eq_true]; exact fun h => (G.no_loop _ h.1).elim

lemma reach_orig {a : G.V} {w : Fork G} (h : R (.orig a) w) :
    ∃ b, w = .orig b ∧ ReflTransGen G.adj a b := by
  induction h with
  | refl => exact ⟨a, rfl, .refl⟩
  | @tail w₁ w₂ _ e ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    cases w₂ <;> simp only [E] at e
    exact ⟨_, rfl, hb.tail e.1⟩

lemma into_tang {w : Fork G} {a h} (p : R w (.tang a h)) : w = .tang a h := by
  rcases p.cases_tail with h' | ⟨u, -, e⟩
  · exact h'.symm
  · cases u <;> simp [E] at e

lemma cycle {a b : G.V} (e : G.adj a b) (p : ReflTransGen G.adj b a) : False :=
  G.no_loop a (G.directed _ _ (.single e) p ▸ e)

/-- §1.3: "this gives a new oriented graph Γ̄, also without oriented cycles". -/
theorem acyclic {u v : Fork G} (h₁ : R u v) (h₂ : R v u) : u = v := by
  cases u with
  | orig a =>
    obtain ⟨b, rfl, hab⟩ := reach_orig h₁
    obtain ⟨c, hc, hba⟩ := reach_orig h₂
    cases hc; rw [G.directed _ _ hab hba]
  | tang => exact (into_tang h₂).symm
  | star a h =>
    rcases h₂.cases_tail with h' | ⟨w, hvw, e⟩
    · exact h'
    · cases w <;> simp only [E] at e
      subst e; cases into_tang (h₁.trans hvw)

/-- §1.3, §1.5: C = C(Γ̄) as a poset: an arrow `u → v` in C iff a path `v ⇝ u` in Γ̄
("we note x ≤ y when there exists a morphism from x to y"). Antisymmetry is Prop. 1.1 (i). -/
instance : PartialOrder (Fork G) where
  le u v := R v u
  le_refl _ := .refl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := acyclic h₂ h₁

variable (G) in
/-- §1.5: "X denotes the set of vertices of Γ̄ of type a or of type A", with the induced order:
the full subcategory C_X of C. -/
abbrev X := {u : Fork G // ∀ a h, u ≠ .star a h}

/-- `x` is strictly below its parent in Γ̄. -/
lemma lt_of_E {x y : X G} (e : E y.1 x.1) : x < y :=
  lt_of_le_of_ne (.single e) fun h => E_irrefl _ (h ▸ e)

/-- Thm 1.2: "the maximal elements are of two types: the input layers and the tangs". -/
theorem isMax_cases {x : X G} (hx : IsMax x) :
    (∃ a, x.1 = .orig a ∧ Input a) ∨ ∃ a h, x.1 = .tang a h := by
  obtain ⟨x | x | x, hs⟩ := x
  · refine .inl ⟨x, rfl, fun y e => ?_⟩
    by_cases c : Conv x
    · cases into_tang (hx (lt_of_E (x := ⟨.orig x, hs⟩) (y := ⟨.tang x c, by simp⟩) rfl).le)
    · obtain ⟨_, h, p⟩ :=
        reach_orig (hx (lt_of_E (x := ⟨.orig x, hs⟩) (y := ⟨.orig y, by simp⟩) ⟨e, c⟩).le)
      cases h; exact cycle e p
  · exact (hs _ _ rfl).elim
  · exact .inr ⟨_, _, rfl⟩

/-- Thm 1.2: "the minimal elements are of two types: the output layers and the tips". -/
theorem isMin_cases {x : X G} (hx : IsMin x) : ∃ a, x.1 = .orig a ∧ (Output a ∨ Tip a) := by
  obtain ⟨x | x | x, hs⟩ := x
  · refine ⟨x, rfl, or_iff_not_imp_right.2 fun t y e => ?_⟩
    have c : ¬ Conv y := fun c => t ⟨y, e, c⟩
    obtain ⟨_, h, p⟩ :=
      reach_orig (hx (lt_of_E (x := ⟨.orig y, by simp⟩) (y := ⟨.orig x, hs⟩) ⟨e, c⟩).le)
    cases h; exact cycle e p
  · exact (hs _ _ rfl).elim
  · cases into_tang (hx (lt_of_E (x := ⟨.orig x, by simp⟩) (y := ⟨.tang x _, hs⟩) rfl).le)

/-- Thm 1.2 (converse parts): tangs are maximal ... -/
theorem tang_isMax {a h} : IsMax (⟨.tang a h, by simp⟩ : X G) := fun _ p =>
  (Subtype.ext (into_tang p)).le

/-- ... outputs are minimal ... -/
theorem output_isMin {a} (ha : Output a) : IsMin (⟨.orig a, by simp⟩ : X G) := fun y p => by
  obtain ⟨b, hb, p⟩ := reach_orig p
  rcases p.cases_head with rfl | ⟨c, e, -⟩
  · exact (Subtype.ext hb).ge
  · exact (ha c e).elim

/-- ... and inputs are maximal when they are not tips (the paper's convention of duplicating
inputs, §1.3; an input which is also a tip lies below the tang of its fork). -/
theorem input_isMax {a} (ha : Input a) (t : ¬ Tip a) : IsMax (⟨.orig a, by simp⟩ : X G) :=
  fun y p => by
    rcases p.cases_tail with h | ⟨w, -, e⟩
    · exact (Subtype.ext h).ge
    · cases w with
      | orig x => exact (ha x e.1).elim
      | star b c => exact (t ⟨b, e, c⟩).elim
      | tang b c =>
        cases (e : b = a)
        simp [Conv, Finset.filter_eq_empty_iff.2 fun x _ => ha x] at c

/-- Two parents in Γ̄ of a layer which is not a tip coincide. -/
lemma parent_unique {a} (t : ¬ Tip a) {w w' : Fork G} (e : E w (.orig a)) (e' : E w' (.orig a)) :
    w = w' := by
  cases w <;> cases w' <;> simp only [E] at e e'
  all_goals first
    | exact (t ⟨_, e, ‹_›⟩).elim | exact (t ⟨_, e', ‹_›⟩).elim
    | (subst e; exact (e'.2 ‹_›).elim) | (subst e'; exact (e.2 ‹_›).elim)
    | (subst e e'; rfl)
    | skip
  have : (Finset.univ.filter (G.adj · a)).card ≤ 1 := not_lt.1 e.2
  exact congrArg _ (Finset.card_le_one.1 this _ (by simpa using e.1) _ (by simpa using e'.1))

/-- Covering in X: away from tips, an upper cover is a parent in Γ̄. -/
lemma E_of_covBy {x y : X G} (t : ∀ a, x.1 = .orig a → ¬ Tip a) (h : x ⋖ y) : E y.1 x.1 := by
  rcases (show R y.1 x.1 from h.le).cases_tail with h' | ⟨w, p, e⟩
  · exact (h.ne (Subtype.ext h')).elim
  · have hw : ∀ a c, w ≠ .star a c := by
      rintro a c rfl; cases hx : x.1 <;> simp only [E, ne_eq, hx] at e; exact t _ hx ⟨a, e, c⟩
    have := eq_of_le_of_not_lt (show (⟨w, hw⟩ : X G) ≤ y from p) (h.2 (lt_of_E e))
    exact this ▸ e

/-- §1.5, Remark after Thm 1.2: "the only possible divergences happen at tips". -/
theorem divergence {x y z : X G} (hy : x ⋖ y) (hz : x ⋖ z) :
    y = z ∨ ∃ a, x.1 = .orig a ∧ Tip a := by
  by_contra! H
  have ey := E_of_covBy H.2 hy; have ez := E_of_covBy H.2 hz
  obtain ⟨x | x | x, hs⟩ := x
  · exact H.1 (Subtype.ext (parent_unique (H.2 x rfl) ey ez))
  · exact hs _ _ rfl
  · cases hy' : y.1 <;> simp [hy', E] at ey

/-! ## §1.3 and §1.5: the topos C∼ -/

section Topos
open CategoryTheory

lemma tine_le {x a : G.V} (h : Conv a) (e : G.adj x a) : (.orig x : Fork G) ≤ .star a h :=
  .single e

/-- Every arrow into `A★` is the identity or factors through a tine `a' → A★`. -/
lemma le_star {V : Fork G} {a h} (f : V ≤ .star a h) :
    V = .star a h ∨ ∃ x, G.adj x a ∧ V ≤ .orig x := by
  rcases (show R (.star a h) V from f).cases_head with h' | ⟨w, e, p⟩
  · exact .inl h'.symm
  · cases w <;> simp only [E] at e
    exact .inr ⟨_, e, p⟩

/-- §1.3: "in every object x of C the only covering is the full category C|x, except when x is
of the type of A★, where we add the covering made by the arrows of the type a' → A★". -/
def Cov : (U : Fork G) → Sieve U → Prop
  | .star a h, S => ∀ x (e : G.adj x a), S (homOfLE (tine_le h e))
  | _, S => S = ⊤

lemma cov_top (U : Fork G) : Cov U ⊤ := by cases U <;> simp [Cov]

variable (G) in
/-- The Grothendieck topology J of §1.3. -/
def J : GrothendieckTopology (Fork G) where
  sieves := Cov
  top_mem' := cov_top
  pullback_stable' U V S f hS := by
    cases U with
    | star a h =>
      rcases le_star f.le with rfl | ⟨x, e, hV⟩
      · intro y e'
        change S (homOfLE (tine_le h e') ≫ f)
        exact Subsingleton.elim (homOfLE (tine_le h e')) (homOfLE (tine_le h e') ≫ f) ▸ hS y e'
      · rw [S.pullback_eq_top_of_mem
          (Subsingleton.elim (homOfLE hV ≫ homOfLE (tine_le h e)) f ▸
            S.downward_closed (hS x e) _)]
        exact cov_top V
    | _ => rw [show S = ⊤ from hS, Sieve.pullback_top]; exact cov_top V
  transitive' U S hS R' hR := by
    cases U with
    | star a h => exact fun x e => by simpa using Sieve.id_mem_iff_eq_top.2 (hR (hS x e))
    | _ =>
      have hS' : S = ⊤ := hS
      simpa using hR (f := 𝟙 _) (by rw [hS']; trivial)

/-- Comparison lemma (Mathlib): if a fully faithful, cover-dense functor `F` between partial
orders meets only trivial covers (every cover of `F x` contains the identity), restricting
sheaves along `F` is an equivalence onto all presheaves. -/
lemma restrict_isEquivalence {C D : Type} [PartialOrder C] [Preorder D] (F : C ⥤ D)
    [F.Full] [F.Faithful] (K : GrothendieckTopology D) [F.IsCoverDense K]
    (hK : ∀ {x} (S : Sieve (F.obj x)), S ∈ K _ → S (𝟙 _)) :
    (sheafToPresheaf K (Type) ⋙ (Functor.whiskeringLeft _ _ _).obj F.op).IsEquivalence := by
  have h {x} (S : Sieve x) :
      S.functorPushforward F ∈ K (F.obj x) ↔ S ∈ (⊥ : GrothendieckTopology C) x := by
    rw [GrothendieckTopology.bot_covering]
    refine ⟨fun h => ?_, fun h => by subst h; rw [Sieve.functorPushforward_top]; exact K.top_mem _⟩
    obtain ⟨z, g, k, hg, -⟩ := hK _ h
    obtain rfl : z = x := le_antisymm g.le (F.preimage k).le
    rwa [Subsingleton.elim g (𝟙 _), Sieve.id_mem_iff_eq_top] at hg
  have : F.IsDenseSubsite ⊥ K := { functorPushforward_mem_iff := h _ }
  exact inferInstanceAs (Functor.sheafPushforwardContinuous F (Type) ⊥ K ⋙
    (sheafBotEquivalence (C := C) (A := Type)).functor).IsEquivalence

variable (G) in
/-- The inclusion of the full subcategory C_X into C. -/
abbrev ι : X G ⥤ Fork G := (Subtype.mono_coe _).functor

instance : (ι G).Full := ⟨fun f => ⟨homOfLE f.le, rfl⟩⟩
instance : (ι G).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩

instance : (ι G).IsCoverDense (J G) := ⟨fun U => by
  cases U with
  | star a h =>
    exact fun x _ => Presieve.in_coverByImage (ι G) (X := .star a h)
      (Y := ⟨.orig x, by simp⟩) _
  | _ =>
    exact (Sieve.id_mem_iff_eq_top).1
      (Presieve.in_coverByImage (ι G) (Y := ⟨_, by simp⟩) (𝟙 _))⟩

variable (G) in
/-- Prop. 1.1 (ii): "every presheaf on C induces a presheaf on C_X". -/
abbrev restrict : ((Fork G)ᵒᵖ ⥤ Type) ⥤ ((X G)ᵒᵖ ⥤ Type) :=
  (Functor.whiskeringLeft _ _ _).obj (ι G).op

/-- Prop. 1.1 (iii): "for every presheaf on C_X, there exists a unique sheaf on C which induces
it" — restriction from sheaves on (C, J) to presheaves on C_X is an equivalence. -/
theorem prop_1_1_iii : (sheafToPresheaf (J G) (Type) ⋙ restrict G).IsEquivalence :=
  restrict_isEquivalence (ι G) (J G) fun {x} _ h => by
    obtain ⟨u | u | u, hu⟩ := x <;>
      first | exact (hu _ _ rfl).elim | exact Sieve.id_mem_iff_eq_top.2 h

/-- Corollary of Prop. 1.1: "C∼ is naturally equivalent to the category of presheaves C_X^∧". -/
noncomputable def cor_1 : Sheaf (J G) (Type) ≌ ((X G)ᵒᵖ ⥤ Type) :=
  haveI := prop_1_1_iii (G := G); (sheafToPresheaf (J G) (Type) ⋙ restrict G).asEquivalence

variable (G) in
/-- §1.5, Definitions 1: X with the (lower) Alexandrov topology. -/
abbrev XTop := Topology.WithLowerSet (X G)

variable (G) in
/-- The basis `U_α = {β ≤ α}` of the Alexandrov topology. -/
abbrev U : X G ⥤ TopologicalSpace.Opens (XTop G) :=
  Monotone.functor (f := fun α => ⟨Set.Iic (Topology.WithLowerSet.toLowerSet α),
    Topology.IsLowerSet.isOpen_iff_isLowerSet.2 (isLowerSet_Iic _)⟩)
    fun _ _ h => Set.Iic_subset_Iic.2 h

instance : (U G).Full :=
  ⟨fun f => ⟨homOfLE (Set.Iic_subset_Iic.1 (show Set.Iic _ ⊆ Set.Iic _ from f.le)), rfl⟩⟩
instance : (U G).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩

instance : (U G).IsCoverDense (Opens.grothendieckTopology (XTop G)) := ⟨fun V x hx =>
  ⟨(U G).obj (Topology.WithLowerSet.ofLowerSet x), homOfLE fun y (hy : y ≤ x) =>
    (Topology.IsLowerSet.isOpen_iff_isLowerSet.1 V.2) hy hx,
   Presieve.in_coverByImage _ _, Set.self_mem_Iic⟩⟩

/-- Prop. 1.2: "every presheaf of sets over the category C_X can be extended to a sheaf on X for
the Alexandrov topology, and this extension is unique up to a unique isomorphism". -/
theorem prop_1_2 :
    (sheafToPresheaf (Opens.grothendieckTopology (XTop G)) (Type) ⋙
      (Functor.whiskeringLeft _ _ _).obj (U G).op).IsEquivalence :=
  restrict_isEquivalence (U G) _ fun {x} S h => by
    obtain ⟨V, f, hf, hx⟩ := h (Topology.WithLowerSet.toLowerSet x) Set.self_mem_Iic
    have hV : (U G).obj x ≤ V := fun y (hy : y ≤ _) =>
      (Topology.IsLowerSet.isOpen_iff_isLowerSet.1 V.2) hy hx
    simpa [Subsingleton.elim (homOfLE hV ≫ f) (𝟙 _)] using S.downward_closed hf (homOfLE hV)

/-- Corollary of Prop. 1.2: "the category C∼ is equivalent to the category Sh(X) of sheaves of X,
in the ordinary topological sense, for the (lower) Alexandrov topology". -/
noncomputable def cor_2 : Sheaf (J G) (Type) ≌ Sheaf (Opens.grothendieckTopology (XTop G)) (Type) :=
  haveI := prop_1_2 (G := G)
  cor_1.trans
    (sheafToPresheaf _ (Type) ⋙ (Functor.whiskeringLeft _ _ _).obj (U G).op).asEquivalence.symm

end Topos

/-! ## Networks given by their edges -/

/-- The network on the layers `0, …, n-1` with the edges `l`, each from a lower to a higher layer
(so it is acyclic by construction). -/
abbrev ofEdges (n : ℕ) (l : List (ℕ × ℕ)) (h : ∀ e ∈ l, e.1 < e.2) : Γ where
  V := Fin n
  adj x y := (x.val, y.val) ∈ l
  no_loop a ha := lt_irrefl _ (h _ ha)
  directed a b h₁ h₂ := by
    have mono : ∀ {a b : Fin n}, ReflTransGen (fun x y : Fin n => (x.val, y.val) ∈ l) a b → a ≤ b :=
      fun p => by
        induction p with
        | refl => exact le_rfl
        | tail _ e ih => exact ih.trans (h _ e).le
    exact le_antisymm (mono h₁) (mono h₂)

/-! ## Example: a residual block  0 → 1 → 2 → 3,  1 → 3  (skip connection)

Layer 3 is convergent with tips 1 and 2; the input 0 is not a tip, as the paper recommends. -/

/-- The residual block. -/
abbrev res : Γ := ofEdges 4 [(0, 1), (1, 2), (2, 3), (1, 3)] (by decide)

lemma conv_three : Conv (G := res) 3 := by decide

/-- The input layer `0` of `res`. -/
def x₀ : X res := ⟨.orig 0, by simp⟩
/-- The layer `1` of `res` (a tip of `3`). -/
def x₁ : X res := ⟨.orig 1, by simp⟩
/-- The layer `2` of `res` (a tip of `3`). -/
def x₂ : X res := ⟨.orig 2, by simp⟩
/-- The tang `A₃` of the convergent layer `3`. -/
def A₃ : X res := ⟨.tang 3 conv_three, by simp⟩
/-- The star `A★₃` of the convergent layer `3`. -/
def S₃ : Fork res := .star 3 conv_three

end Γ
