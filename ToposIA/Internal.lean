/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Logic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.ByContra

/-!
# The logic of the data inside the topos

The topos of the network is `Sh(C, J) ≃ PSh(X)` (`cor_1`). Here the data and the propositions about
them become **objects and subobjects of that topos**, and "the layer decides `P`" becomes an
internal statement.

* `dataImage`: the image of the data, a subobject `D ↪ X^w` (at `y`: the local forward passes
  realized by some sample). It is a subobject because the observables form a cone (`obs_res`).
* `imageOf P`: for a proposition `P ⊆ Ω`, the subobject `D_P ↪ D` of passes realized by a sample of
  `P`.
* `mixedStates P = D_P ⊓ D_¬P`: the subobject of **mixed states**, a meet in the Heyting algebra
  `Sub(X^w)`.
* `truthEquiv`: the subobjects of the terminal presheaf, which are the global truth values of the
  topos, are the lower sets of `X`.
* `existsTruth_eq_range`: the truth value `∃ s ∈ S` is the categorical image of `S → 1`;
* `exists_mixed_eq_undecided`: **the truth value of `∃ s, s is mixed` is the set of points that do
  not decide `P`.** This is the Kripke–Joyal reading of `undecided` (`ToposIA.Logic`), now a
  theorem.
* `forces_not_mixed_iff`: the topos forces `¬ ∃ s mixed` at stage `y` iff every minimal point below
  `y` (an output or a tip, Thm 1.2) decides `P`. The intuitionistic negation of the topos looks at
  the bottom of the network.
-/

open CategoryTheory Opposite

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} (ε : Ω → ∀ b, Input b → E b)

lemma Xw_map_obs {x y : X G} (h : x ≤ y) (ω : Ω) :
    (Xw f w).map (homOfLE h).op (obs f w ε y ω) = obs f w ε x ω :=
  (obs_res f w ε h ω).symm

/-- `D_P`: at `y`, the local forward passes realized by some sample of `P`. -/
def imageOf (P : Set Ω) : Subfunctor (Xw f w) where
  obj y := obs f w ε y.unop '' P
  map {y x} i := by
    rintro _ ⟨ω, hω, rfl⟩
    exact ⟨ω, hω, (Xw_map_obs f w ε (leOfHom i.unop) ω).symm⟩

/-- The image of the data, `D = D_Ω ↪ X^w`. -/
def dataImage : Subfunctor (Xw f w) := imageOf f w ε Set.univ

lemma imageOf_le_dataImage (P : Set Ω) : imageOf f w ε P ≤ dataImage f w ε :=
  fun _ => Set.image_mono (Set.subset_univ P)

/-- The subobject of mixed states of `P`: realized both by a sample of `P` and by a sample of `¬P`.
-/
def mixedStates (P : Set Ω) : Subfunctor (Xw f w) := imageOf f w ε P ⊓ imageOf f w ε Pᶜ

lemma mixedStates_obj (P : Set Ω) (y : X G) :
    (mixedStates f w ε P).obj (op y) = Graded.mixed (obs f w ε y) P := rfl

/-! ## Global truth values -/

variable (G) in
/-- The terminal presheaf on `X`. -/
abbrev one : (X G)ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- **The global truth values of the topos are the lower sets of `X`**: subobjects of the terminal
presheaf `≃o` lower sets. -/
def truthEquiv : Subfunctor (one G) ≃o LowerSet (X G) where
  toFun S := ⟨{y | PUnit.unit ∈ S.obj (op y)}, fun _ x hxy hy => S.map (homOfLE hxy).op hy⟩
  invFun U := ⟨fun y => {_u | y.unop ∈ U}, fun i _ hy => U.lower (leOfHom i.unop) hy⟩
  left_inv S := by
    ext y u
    cases u
    rfl
  right_inv U := rfl
  map_rel_iff' {S T} := by
    constructor
    · intro h y u hu
      cases u
      exact h hu
    · intro h y hy
      exact h (op y) hy

/-- The image of a subobject in the terminal presheaf: the internal truth value of `∃ s, s ∈ S`, as
the lower set of stages where `S` has an element. -/
def existsTruth {F : (X G)ᵒᵖ ⥤ Type} (S : Subfunctor F) : LowerSet (X G) :=
  ⟨{y | (S.obj (op y)).Nonempty}, fun _ _ hxy ⟨_, hs⟩ => ⟨_, S.map (homOfLE hxy).op hs⟩⟩

/-- The unique map from a subobject to the terminal presheaf. -/
def toOne {F : (X G)ᵒᵖ ⥤ Type} (S : Subfunctor F) : S.toFunctor ⟶ one G where
  app _ := ↾ fun _ => PUnit.unit

/-- **`existsTruth` is the categorical image**: the image (`Subfunctor.range`) of `S → 1`, read as a
lower set. -/
theorem existsTruth_eq_range {F : (X G)ᵒᵖ ⥤ Type} (S : Subfunctor F) :
    truthEquiv (Subfunctor.range (toOne S)) = existsTruth S := by
  ext y
  change PUnit.unit ∈ Set.range _ ↔ (S.obj (op y)).Nonempty
  constructor
  · rintro ⟨s, -⟩; exact ⟨s.1, s.2⟩
  · rintro ⟨s, hs⟩; exact ⟨⟨s, hs⟩, rfl⟩

/-- **`∃ s mixed` is the undecidedness of `P`.** -/
theorem exists_mixed_eq_undecided (P : Set Ω) :
    existsTruth (mixedStates f w ε P) = undecided f w ε P := by
  ext y
  change (Graded.mixed (obs f w ε y) P).Nonempty ↔ ¬ Decided f w ε y P
  rw [Decided, Set.nonempty_iff_ne_empty]

/-- **What the topos forces about decisions.** At stage `y` the topos forces `¬ ∃ s mixed` iff every
minimal point below `y` (an output or a tip) decides `P`; equivalently, every point below `y`
decides `P`. -/
theorem forces_not_mixed_iff (P : Set Ω) (y : X G) :
    y ∈ (existsTruth (mixedStates f w ε P))ᶜ ↔ ∀ m ≤ y, IsMin m → Decided f w ε m P := by
  rw [exists_mixed_eq_undecided, DoubleNeg.mem_compl_iff]
  simp only [mem_undecided, not_not]
  refine ⟨fun h m hm _ => h m hm, fun h x hx => ?_⟩
  obtain ⟨m, hmx, hmin⟩ : ∃ m, m ≤ x ∧ IsMin m := by
    obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := X G)).has_min {z | z ≤ x} ⟨x, (le_rfl : x ≤ x)⟩
    exact ⟨m, hm, fun z hz => by
      by_contra hne
      exact hmin z (hz.trans hm) (lt_of_le_of_ne hz fun e => hne (e ▸ le_rfl))⟩
  exact decided_mono f w ε hmx (h m (hmx.trans hx) hmin)

end Γ
