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

A layer with a symmetry is a `K`-set for a group `K` (BB write `Gₐ`; here `G` is the network). The
topos of `K`-sets is the "fibre" of the stack of §2. This library formalizes only the group case;
the stacks of BB §2–3 are in the library `BB` (Thm 2.1 for the classifiers of a stack:
`BB.thm_2_1`).

* `invariantSets`: the subobjects of a `K`-set `α` (the `K`-invariant subsets) form a **Boolean
  algebra**. This is the paper's "the presheaves on a groupoid form a Boolean topos". Its atoms are
  the orbits (`isAtom_iff`), the paper's "atoms `Zᵢ` made of irreducible `Gₐ`-sets".
* Lemma 2.1 (`invariantSets_le`, `image_mem`, `forallImage_mem`): restriction along `φ : K' →* K` is
  a morphism of Boolean algebras (an inclusion of Boolean subalgebras of `Set α`). The quantifiers
  `∃_h` and `∀_h` along an equivariant map preserve invariance, so restriction commutes with them.
* The practical side, "compatible with the actions … implies that the linear part is made by
  convolutions" (§2.1):
  - `layer_equivariant_iff`: a linear layer `R^α → R^β` is `K`-equivariant iff its weights satisfy
    `W (k y) (k x) = W y x`;
  - `weightsEquiv`, `finrank_invWeights`: such weights are the functions on the orbits of `K` on
    `β × α`, so **the number of free parameters is the number of orbits**;
  - `translation_invariant_iff_conv`: for translations of a group `A` acting on itself, equivariant
    layers are exactly convolutions `W y x = k (y - x)`.
-/

open MulAction Set

namespace Invariance

variable (K : Type*) [Group K]

/-- The subsets invariant under `φ(K')`, for a group morphism `φ : K' →* K`. -/
def invariantSetsVia {K' : Type*} [Group K'] (φ : K' →* K) (α : Type*) [MulAction K α] :
    BooleanSubalgebra (Set α) where
  carrier := {S | ∀ (k : K') x, x ∈ S → φ k • x ∈ S}
  supClosed' _ hS _ hT k x hx := hx.elim (fun h => .inl (hS k x h)) (fun h => .inr (hT k x h))
  infClosed' _ hS _ hT k x hx := ⟨hS k x hx.1, hT k x hx.2⟩
  compl_mem' {S} hS k x hx hkx := hx (by have := hS k⁻¹ _ hkx; rwa [map_inv, inv_smul_smul] at this)
  bot_mem' _ _ h := h

/-- **The topos of a group is Boolean**: the subobjects of a `K`-set, i.e. its invariant subsets,
form a Boolean algebra. -/
abbrev invariantSets (α : Type*) [MulAction K α] : BooleanSubalgebra (Set α) :=
  invariantSetsVia K (MonoidHom.id K) α

variable {K} {α : Type*} [MulAction K α]

lemma mem_invariantSets {S : Set α} : S ∈ invariantSets K α ↔ ∀ (k : K) x, x ∈ S → k • x ∈ S :=
  Iff.rfl

lemma orbit_mem (x : α) : orbit K x ∈ invariantSets K α := by
  rintro k _ ⟨h, rfl⟩; exact ⟨k * h, mul_smul k h x⟩

/-- The atoms of the Boolean algebra of invariant subsets are exactly the orbits. -/
theorem isAtom_iff (S : invariantSets K α) : IsAtom S ↔ ∃ x, (S : Set α) = orbit K x := by
  have sub : ∀ (T : invariantSets K α) x, x ∈ (T : Set α) → orbit K x ⊆ T := by
    rintro T x hx _ ⟨k, rfl⟩; exact T.2 k x hx
  constructor
  · rintro ⟨hne, hmin⟩
    obtain ⟨x, hx⟩ : (S : Set α).Nonempty := by
      by_contra h; exact hne (Subtype.ext (Set.not_nonempty_iff_eq_empty.1 h))
    let O : invariantSets K α := ⟨orbit K x, orbit_mem x⟩
    rcases (show O ≤ S from sub S x hx).lt_or_eq with h | h
    · exact absurd (congrArg (x ∈ ·.1) (hmin O h)) (by simp [O, mem_orbit_self])
    · exact ⟨x, congrArg Subtype.val h.symm⟩
  · rintro ⟨x, hS⟩
    have hx₀ : x ∈ (S : Set α) := by rw [hS]; exact mem_orbit_self x
    refine ⟨fun h => by rw [h] at hx₀; simp at hx₀, fun T hT => ?_⟩
    by_contra hne
    obtain ⟨y, hy⟩ : (T : Set α).Nonempty := by
      by_contra h; exact hne (Subtype.ext (Set.not_nonempty_iff_eq_empty.1 h))
    obtain ⟨k, rfl⟩ : y ∈ orbit K x := by have := hT.le hy; rwa [hS] at this
    have hx : x ∈ (T : Set α) := by simpa using T.2 k⁻¹ _ hy
    exact hT.not_ge (show S ≤ T from fun z hz => sub T x hx (by rwa [hS] at hz))

/-! ## Lemma 2.1: restriction along a group morphism -/

/-- Restriction along `φ : K' →* K`: every `K`-invariant set is `K'`-invariant. Both are Boolean
subalgebras of `Set α`, so restriction is a morphism of Boolean algebras. -/
theorem invariantSets_le {K' : Type*} [Group K'] (φ : K' →* K) :
    invariantSets K α ≤ invariantSetsVia K φ α := fun _ hS k x hx => hS (φ k) x hx

/-- **Restriction along a surjective morphism is an isomorphism of logics**: when `φ : K' →* K` is
surjective, a set is `K'`-invariant iff it is `K`-invariant, so propositions propagate both ways. A
three-line lemma about groups; it illustrates the propagation of BB's Thm 2.1 (`λ_α ∘ τ'_α = Id`,
eq. (2.30)) in the group case and is not that theorem, which is about stacks (`BB.thm_2_1`). -/
theorem invariantSets_eq_of_surjective {K' : Type*} [Group K'] {φ : K' →* K}
    (hφ : Function.Surjective φ) : invariantSetsVia K φ α = invariantSets K α :=
  le_antisymm (fun S hS k x hx => by obtain ⟨g', rfl⟩ := hφ k; exact hS g' x hx)
    (invariantSets_le φ)

variable {β : Type*} [MulAction K β]

/-- `∃_h`: the image of an invariant set by an equivariant map is invariant. -/
theorem image_mem {h : β → α} (hh : ∀ (k : K) y, h (k • y) = k • h y) {S : Set β}
    (hS : S ∈ invariantSets K β) : h '' S ∈ invariantSets K α := by
  rintro k _ ⟨y, hy, rfl⟩; exact ⟨k • y, hS k y hy, hh k y⟩

/-- `∀_h`: `{x | ∀ y, h y = x → y ∈ S}` is invariant. -/
theorem forallImage_mem {h : β → α} (hh : ∀ (k : K) y, h (k • y) = k • h y) {S : Set β}
    (hS : S ∈ invariantSets K β) : {x | ∀ y, h y = x → y ∈ S} ∈ invariantSets K α := by
  intro k x hx y hy
  simp only [MonoidHom.id_apply] at hy
  have h1 : h (k⁻¹ • y) = x := by rw [hh, hy, inv_smul_smul]
  simpa using hS k (k⁻¹ • y) (hx _ h1)

/-! ## Equivariant layers -/

variable (R : Type*) [CommRing R] [Fintype α]

/-- A linear layer `R^α → R^β` with weights `W`. -/
def layer (W : β → α → R) (v : α → R) : β → R := fun y => ∑ x, W y x * v x

variable {R}

/-- **A layer is `K`-equivariant iff its weights are `K`-invariant**, `(k v)(x) = v (k⁻¹ x)`. -/
theorem layer_equivariant_iff (W : β → α → R) :
    (∀ (k : K) (v : α → R), layer R W (fun x => v (k⁻¹ • x)) = fun y => layer R W v (k⁻¹ • y)) ↔
      ∀ (k : K) y x, W (k • y) (k • x) = W y x := by
  classical
  constructor
  · intro h k y x
    have := congrFun (h k (Pi.single x 1)) (k • y)
    simpa [layer, Pi.single_apply, inv_smul_eq_iff] using this
  · intro h k v
    funext y
    simp only [layer]
    exact Fintype.sum_equiv (MulAction.toPerm k⁻¹) _ _ fun x => by
      simp only [MulAction.toPerm_apply]; rw [h k⁻¹ y x]

/-- The equivariant weights, a submodule of `β → α → R`. -/
def invWeights : Submodule R (β → α → R) where
  carrier := {W | ∀ (k : K) y x, W (k • y) (k • x) = W y x}
  add_mem' ha hb k y x := by simp [ha k y x, hb k y x]
  zero_mem' _ _ _ := rfl
  smul_mem' c W h k y x := by simp [h k y x]

variable (K α β R)

/-- **Equivariant weights are the functions on the orbits of `K` on `β × α`.** -/
def weightsEquiv : invWeights (K := K) (α := α) (β := β) (R := R) ≃ₗ[R]
    (orbitRel.Quotient K (β × α) → R) where
  toFun W q := Quotient.liftOn' q (fun p => W.1 p.1 p.2) fun p p' ⟨k, hk⟩ => by
    rw [← hk]; exact W.2 k p'.1 p'.2
  invFun φ := ⟨fun y x => φ (Quotient.mk'' (y, x)), fun k y x =>
    congrArg φ (Quotient.sound' ⟨k, rfl⟩)⟩
  map_add' _ _ := funext fun q => Quotient.inductionOn' q fun _ => rfl
  map_smul' _ _ := funext fun q => Quotient.inductionOn' q fun _ => rfl
  left_inv _ := rfl
  right_inv φ := funext fun q => Quotient.inductionOn' q fun _ => rfl

omit [Fintype α] in
/-- **The number of free parameters of an equivariant layer is the number of orbits on `β × α`.** -/
theorem finrank_invWeights {F : Type*} [Field F] [Finite α] [Finite β] :
    Module.finrank F (invWeights (K := K) (α := α) (β := β) (R := F)) =
      Nat.card (orbitRel.Quotient K (β × α)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have : Fintype (orbitRel.Quotient K (β × α)) := Fintype.ofFinite _
  rw [(weightsEquiv K α β F).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]

/-- **CNNs (§2.1)**: a layer on a group `A` that commutes with translations is a convolution. -/
theorem translation_invariant_iff_conv {A S : Type*} [AddGroup A] (W : A → A → S) :
    (∀ t y x, W (t + y) (t + x) = W y x) ↔ ∃ k : A → S, ∀ y x, W y x = k (-x + y) := by
  refine ⟨fun h => ⟨fun d => W d 0, fun y x => ?_⟩, fun ⟨k, hk⟩ t y x => ?_⟩
  · simpa using (h (-x) y x).symm
  · rw [hk, hk, neg_add_rev, add_assoc, neg_add_cancel_left]

end Invariance
