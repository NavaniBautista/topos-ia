/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib.Order.CompleteLattice.SetLike
import Mathlib.Order.CompletePartialOrder
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.BooleanSubalgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.ByContra

/-!
# Belfiore–Bennequin §2.1–2.2: invariance, in the case of groups

A layer with a symmetry is a `G`-set; the topos of `G`-sets is the "fibre" of the stack of §2. The
stacks of BB §2–3 themselves are out of scope: only the group case is formalized.

* `invariantSets`: the subobjects of a `G`-set `X` (the `G`-invariant subsets) form a **Boolean
  algebra**. This is the paper's "the presheaves on a groupoid form a Boolean topos". Its atoms are
  the orbits (`isAtom_iff`), the paper's "atoms `Zᵢ` made of irreducible `Gₐ`-sets".
* Lemma 2.1 (`invariantSets_le`, `image_mem`, `forallImage_mem`): restriction along `φ : G' →* G` is
  a morphism of Boolean algebras (an inclusion of Boolean subalgebras of `Set X`). The quantifiers
  `∃_h` and `∀_h` along an equivariant map preserve invariance, so restriction commutes with them.
* The practical side, "compatible with the actions … implies that the linear part is made by
  convolutions" (§2.1):
  - `layer_equivariant_iff`: a linear layer `R^X → R^Y` is `G`-equivariant iff its weights satisfy
    `W (g y) (g x) = W y x`;
  - `weightsEquiv`, `finrank_invWeights`: such weights are the functions on the orbits of `G` on
    `Y × X`, so **the number of free parameters is the number of orbits**;
  - `translation_invariant_iff_conv`: for translations of a group `A` acting on itself, equivariant
    layers are exactly convolutions `W y x = k (y - x)`.
-/

open MulAction Set

namespace Invariance

variable (G : Type*) [Group G]

/-- The subsets invariant under `φ(G')`, for a group morphism `φ : G' →* G`. -/
def invariantSetsVia {G' : Type*} [Group G'] (φ : G' →* G) (X : Type*) [MulAction G X] :
    BooleanSubalgebra (Set X) where
  carrier := {S | ∀ (g : G') x, x ∈ S → φ g • x ∈ S}
  supClosed' _ hS _ hT g x hx := hx.elim (fun h => .inl (hS g x h)) (fun h => .inr (hT g x h))
  infClosed' _ hS _ hT g x hx := ⟨hS g x hx.1, hT g x hx.2⟩
  compl_mem' {S} hS g x hx hgx := hx (by have := hS g⁻¹ _ hgx; rwa [map_inv, inv_smul_smul] at this)
  bot_mem' _ _ h := h

/-- **The topos of a group is Boolean**: the subobjects of a `G`-set, i.e. its invariant subsets,
form a Boolean algebra. -/
abbrev invariantSets (X : Type*) [MulAction G X] : BooleanSubalgebra (Set X) :=
  invariantSetsVia G (MonoidHom.id G) X

variable {G} {X : Type*} [MulAction G X]

lemma mem_invariantSets {S : Set X} : S ∈ invariantSets G X ↔ ∀ (g : G) x, x ∈ S → g • x ∈ S :=
  Iff.rfl

lemma orbit_mem (x : X) : orbit G x ∈ invariantSets G X := by
  rintro g _ ⟨h, rfl⟩; exact ⟨g * h, mul_smul g h x⟩

/-- The atoms of the Boolean algebra of invariant subsets are exactly the orbits. -/
theorem isAtom_iff (S : invariantSets G X) : IsAtom S ↔ ∃ x, (S : Set X) = orbit G x := by
  have sub : ∀ (T : invariantSets G X) x, x ∈ (T : Set X) → orbit G x ⊆ T := by
    rintro T x hx _ ⟨g, rfl⟩; exact T.2 g x hx
  constructor
  · rintro ⟨hne, hmin⟩
    obtain ⟨x, hx⟩ : (S : Set X).Nonempty := by
      by_contra h; exact hne (Subtype.ext (Set.not_nonempty_iff_eq_empty.1 h))
    let O : invariantSets G X := ⟨orbit G x, orbit_mem x⟩
    rcases (show O ≤ S from sub S x hx).lt_or_eq with h | h
    · exact absurd (congrArg (x ∈ ·.1) (hmin O h)) (by simp [O, mem_orbit_self])
    · exact ⟨x, congrArg Subtype.val h.symm⟩
  · rintro ⟨x, hS⟩
    have hx₀ : x ∈ (S : Set X) := by rw [hS]; exact mem_orbit_self x
    refine ⟨fun h => by rw [h] at hx₀; simp at hx₀, fun T hT => ?_⟩
    by_contra hne
    obtain ⟨y, hy⟩ : (T : Set X).Nonempty := by
      by_contra h; exact hne (Subtype.ext (Set.not_nonempty_iff_eq_empty.1 h))
    obtain ⟨g, rfl⟩ : y ∈ orbit G x := by have := hT.le hy; rwa [hS] at this
    have hx : x ∈ (T : Set X) := by simpa using T.2 g⁻¹ _ hy
    exact hT.not_ge (show S ≤ T from fun z hz => sub T x hx (by rwa [hS] at hz))

/-! ## Lemma 2.1: restriction along a group morphism -/

/-- Restriction along `φ : G' →* G`: every `G`-invariant set is `G'`-invariant. Both are Boolean
subalgebras of `Set X`, so restriction is a morphism of Boolean algebras. -/
theorem invariantSets_le {G' : Type*} [Group G'] (φ : G' →* G) :
    invariantSets G X ≤ invariantSetsVia G φ X := fun _ hS g x hx => hS (φ g) x hx

/-- **Restriction along a surjective morphism is an isomorphism of logics**: when `φ : G' →* G` is
surjective, a set is `G'`-invariant iff it is `G`-invariant, so propositions propagate both ways. A
three-line lemma about groups; it illustrates the propagation of BB's Thm 2.1 (`λ_α ∘ τ'_α = Id`,
eq. (2.30)) in the group case and is not that theorem, which is about stacks (not formalized). -/
theorem invariantSets_eq_of_surjective {G' : Type*} [Group G'] {φ : G' →* G}
    (hφ : Function.Surjective φ) : invariantSetsVia G φ X = invariantSets G X :=
  le_antisymm (fun S hS g x hx => by obtain ⟨g', rfl⟩ := hφ g; exact hS g' x hx)
    (invariantSets_le φ)

variable {Y : Type*} [MulAction G Y]

/-- `∃_h`: the image of an invariant set by an equivariant map is invariant. -/
theorem image_mem {h : Y → X} (hh : ∀ (g : G) y, h (g • y) = g • h y) {S : Set Y}
    (hS : S ∈ invariantSets G Y) : h '' S ∈ invariantSets G X := by
  rintro g _ ⟨y, hy, rfl⟩; exact ⟨g • y, hS g y hy, hh g y⟩

/-- `∀_h`: `{x | ∀ y, h y = x → y ∈ S}` is invariant. -/
theorem forallImage_mem {h : Y → X} (hh : ∀ (g : G) y, h (g • y) = g • h y) {S : Set Y}
    (hS : S ∈ invariantSets G Y) : {x | ∀ y, h y = x → y ∈ S} ∈ invariantSets G X := by
  intro g x hx y hy
  simp only [MonoidHom.id_apply] at hy
  have h1 : h (g⁻¹ • y) = x := by rw [hh, hy, inv_smul_smul]
  simpa using hS g (g⁻¹ • y) (hx _ h1)

/-! ## Equivariant layers -/

variable (R : Type*) [CommRing R] [Fintype X]

/-- A linear layer `R^X → R^Y` with weights `W`. -/
def layer (W : Y → X → R) (v : X → R) : Y → R := fun y => ∑ x, W y x * v x

variable {R}

/-- **A layer is `G`-equivariant iff its weights are `G`-invariant**, `(g v)(x) = v (g⁻¹ x)`. -/
theorem layer_equivariant_iff (W : Y → X → R) :
    (∀ (g : G) (v : X → R), layer R W (fun x => v (g⁻¹ • x)) = fun y => layer R W v (g⁻¹ • y)) ↔
      ∀ (g : G) y x, W (g • y) (g • x) = W y x := by
  classical
  constructor
  · intro h g y x
    have := congrFun (h g (Pi.single x 1)) (g • y)
    simpa [layer, Pi.single_apply, inv_smul_eq_iff] using this
  · intro h g v
    funext y
    simp only [layer]
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x => by
      simp only [MulAction.toPerm_apply]; rw [h g⁻¹ y x]

/-- The equivariant weights, a submodule of `Y → X → R`. -/
def invWeights : Submodule R (Y → X → R) where
  carrier := {W | ∀ (g : G) y x, W (g • y) (g • x) = W y x}
  add_mem' ha hb g y x := by simp [ha g y x, hb g y x]
  zero_mem' _ _ _ := rfl
  smul_mem' c W h g y x := by simp [h g y x]

variable (G X Y R)

/-- **Equivariant weights are the functions on the orbits of `G` on `Y × X`.** -/
def weightsEquiv : invWeights (G := G) (X := X) (Y := Y) (R := R) ≃ₗ[R]
    (orbitRel.Quotient G (Y × X) → R) where
  toFun W q := Quotient.liftOn' q (fun p => W.1 p.1 p.2) fun p p' ⟨g, hg⟩ => by
    rw [← hg]; exact W.2 g p'.1 p'.2
  invFun φ := ⟨fun y x => φ (Quotient.mk'' (y, x)), fun g y x =>
    congrArg φ (Quotient.sound' ⟨g, rfl⟩)⟩
  map_add' _ _ := funext fun q => Quotient.inductionOn' q fun _ => rfl
  map_smul' _ _ := funext fun q => Quotient.inductionOn' q fun _ => rfl
  left_inv _ := rfl
  right_inv φ := funext fun q => Quotient.inductionOn' q fun _ => rfl

omit [Fintype X] in
/-- **The number of free parameters of an equivariant layer is the number of orbits on `Y × X`.** -/
theorem finrank_invWeights {K : Type*} [Field K] [Finite X] [Finite Y] :
    Module.finrank K (invWeights (G := G) (X := X) (Y := Y) (R := K)) =
      Nat.card (orbitRel.Quotient G (Y × X)) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have : Fintype (orbitRel.Quotient G (Y × X)) := Fintype.ofFinite _
  rw [(weightsEquiv G X Y K).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]

/-- **CNNs (§2.1)**: a layer on a group `A` that commutes with translations is a convolution. -/
theorem translation_invariant_iff_conv {A S : Type*} [AddGroup A] (W : A → A → S) :
    (∀ t y x, W (t + y) (t + x) = W y x) ↔ ∃ k : A → S, ∀ y x, W y x = k (-x + y) := by
  refine ⟨fun h => ⟨fun d => W d 0, fun y x => ?_⟩, fun ⟨k, hk⟩ t y x => ?_⟩
  · simpa using (h (-x) y x).symm
  · rw [hk, hk, neg_add_rev, add_assoc, neg_add_cancel_left]

end Invariance
