/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Invariance
import Mathlib

/-!
# Belfiore–Bennequin §2.2, Lemma 2.2, and Appendix C: induced group actions and connected groupoids

The rest of the case of groups (the first part is `ToposIA.Invariance`):

* Lemma 2.2 (p. 28): for a group morphism `φ : G' →* G` and a `G'`-set `X'`, the subobjects of `X'`
  correspond, as an order isomorphism, to the subobjects of the induced `G`-set `G ×_{G'} X'`.
* Prop C.1 (p. 126): a connected groupoid is equivalent to the group of automorphisms of any of its
  objects.
* Prop C.2 (p. 128), erratum: the topos of `ℤ/2`-sets is not equivalent to `Set`.
-/

open MulAction Set

namespace Invariance

variable (G : Type*) [Group G]

/-! ## Lemma 2.2: subobjects of an induced `G`-set -/

section Lemma22

variable {G}
variable {G' : Type*} [Group G'] (φ : G' →* G) (X' : Type*) [MulAction G' X']

/-- `(g, x) ~ (g φ(h)⁻¹, h x)`: the relation defining `G ×_{G'} X'`. -/
def indSetoid : Setoid (G × X') where
  r p q := ∃ h : G', p = (q.1 * (φ h)⁻¹, h • q.2)
  iseqv := ⟨fun p => ⟨1, by simp⟩, fun ⟨h, e⟩ => ⟨h⁻¹, by rw [e]; simp⟩,
    fun ⟨h, e⟩ ⟨k, e'⟩ => ⟨h * k, by rw [e, e']; simp [mul_assoc, smul_smul]⟩⟩

/-- The induced `G`-set `F_!(X') = G ×_{G'} X'`. -/
abbrev Ind := Quotient (indSetoid φ X')

/-- The class of `(g, x)`. -/
def mk (g : G) (x : X') : Ind φ X' := Quotient.mk _ (g, x)

lemma mk_eq_mk {g g' : G} {x x' : X'} :
    mk φ X' g x = mk φ X' g' x' ↔ ∃ h : G', g = g' * (φ h)⁻¹ ∧ x = h • x' := by
  rw [mk, mk, Quotient.eq]
  exact ⟨fun ⟨h, e⟩ => ⟨h, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩,
    fun ⟨h, e₁, e₂⟩ => ⟨h, Prod.ext e₁ e₂⟩⟩

instance : MulAction G (Ind φ X') where
  smul k := Quotient.map (fun p => (k * p.1, p.2)) fun p q ⟨h, e⟩ =>
      ⟨h, by rw [e]; simp [mul_assoc]⟩
  one_smul q := Quotient.inductionOn q fun p => congrArg (Quotient.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul k l q := Quotient.inductionOn q fun p =>
    congrArg (Quotient.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

lemma smul_mk (k g : G) (x : X') : k • mk φ X' g x = mk φ X' (k * g) x := rfl

/-- The image `G ×_{G'} S'` of a subset `S' ⊆ X'`. -/
def img (S' : Set X') : Set (Ind φ X') := {q | ∃ g, ∃ x ∈ S', q = mk φ X' g x}

/-- The fibre over `1` of a subset of the induced set. -/
def pre (T : Set (Ind φ X')) : Set X' := {x | mk φ X' 1 x ∈ T}

lemma pre_img {S' : Set X'} (hS : S' ∈ invariantSetsVia G' (MonoidHom.id G') X') :
    pre φ X' (img φ X' S') = S' := by
  ext x
  refine ⟨fun ⟨g, y, hy, e⟩ => ?_, fun hx => ⟨1, x, hx, rfl⟩⟩
  obtain ⟨h, -, rfl⟩ := (mk_eq_mk φ X').1 e
  exact hS h y hy

/-- **Lemma 2.2**: `S' ↦ G ×_{G'} S'` is an order isomorphism from the subobjects of the `G'`-set
`X'` onto those of the induced `G`-set `F_!(X')`; hence an isomorphism of Boolean (Heyting)
algebras. -/
def lemma_2_2 : invariantSetsVia G' (MonoidHom.id G') X' ≃o invariantSets G (Ind φ X') where
  toFun S := ⟨img φ X' S, by
    rintro k _ ⟨g, x, hx, rfl⟩; exact ⟨k * g, x, hx, rfl⟩⟩
  invFun T := ⟨pre φ X' T, fun h x hx => by
    have : mk φ X' 1 (h • x) = φ h • mk φ X' 1 x := by
      rw [smul_mk, mk_eq_mk]; exact ⟨h, by simp, rfl⟩
    change mk φ X' 1 _ ∈ (T : Set _)
    rw [MonoidHom.id_apply, this]; exact T.2 (φ h) _ hx⟩
  left_inv S := Subtype.ext (pre_img φ X' S.2)
  right_inv T := Subtype.ext (by
    ext q
    induction q using Quotient.inductionOn with | h p => ?_
    refine ⟨fun ⟨g, x, hx, e⟩ => ?_, fun hq => ⟨p.1, p.2, ?_, rfl⟩⟩
    · rw [e, show mk φ X' g x = g • mk φ X' 1 x by rw [smul_mk, mul_one]]
      exact T.2 g _ hx
    · change mk φ X' 1 _ ∈ (T : Set _)
      have := T.2 p.1⁻¹ _ hq
      rwa [show (Quotient.mk _ p : Ind φ X') = mk φ X' p.1 p.2 from rfl, smul_mk,
        MonoidHom.id_apply, inv_mul_cancel]
        at this)
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · intro x hx
      have h' : img φ X' S₁ ⊆ img φ X' S₂ := h
      have : x ∈ pre φ X' (img φ X' S₂) := h' ⟨1, x, hx, rfl⟩
      rwa [pre_img φ X' S₂.2] at this
    · rintro _ ⟨g, x, hx, rfl⟩; exact ⟨g, x, h hx, rfl⟩

end Lemma22

/-! ## Appendix C, Prop C.1: a connected groupoid is equivalent to its group -/

section AppendixC

open CategoryTheory

variable {C : Type*} [Groupoid C] (O : C)

/-- **Prop C.1**: a connected groupoid is equivalent to the full subcategory on one object `O`. That
subcategory has a single hom-set, the vertex group `O ⟶ O` (`propC1_hom`). -/
noncomputable def propC1 (conn : ∀ x y : C, Nonempty (x ⟶ y)) :
    ObjectProperty.FullSubcategory (fun x : C => x = O) ≌ C :=
  haveI : (ObjectProperty.ι (fun x : C => x = O)).EssSurj :=
    ⟨fun x => ⟨⟨O, rfl⟩, ⟨asIso (conn O x).some⟩⟩⟩
  haveI : (ObjectProperty.ι (fun x : C => x = O)).IsEquivalence := {}
  (ObjectProperty.ι (fun x : C => x = O)).asEquivalence

/-- The only hom-set of the one-object category is the vertex group of `O`. -/
def propC1_hom : ((⟨O, rfl⟩ : ObjectProperty.FullSubcategory (fun x : C => x = O)) ⟶ ⟨O, rfl⟩) ≃
    (O ⟶ O) :=
  (ObjectProperty.fullyFaithfulι _).homEquiv

/-- The group `ℤ/2`. -/
abbrev G2 := Multiplicative (ZMod 2)

/-- Right multiplication by the generator, an endomorphism of the free `ℤ/2`-set. -/
def rmul : Action.ofMulAction G2 G2 ⟶ Action.ofMulAction G2 G2 :=
  ⟨TypeCat.ofHom (fun x : G2 => x * Multiplicative.ofAdd (1 : ZMod 2)), fun g => by
    ext x; exact mul_assoc g x _⟩

/-- **Erratum, Prop C.2** (p. 127), in the reading `E = E_G`, the topos of presheaves on a groupoid.
The paper says `E` is isomorphic to `Sh(Ω_K; J_K)`, the sheaves on a discrete space (`≃ Set^K`,
localic). For `G = ℤ/2` and `X` a point (`K = 1`) this would give `ℤ/2-Set ≃ Set`, which is false.
The free `ℤ/2`-set is not initial, so its image in `Set` would be nonempty. A point of it would then
come from a `ℤ/2`-map `1 → ℤ/2`, i.e. a fixed point, and there is none. -/
theorem propC2_false : IsEmpty (Action (Type) G2 ≌ Type) := ⟨fun e => by
  have hne : Nonempty (e.functor.obj (Action.ofMulAction G2 G2)) := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : rmul = 𝟙 _ := e.functor.map_injective (by ext x; exact (h.false x).elim)
    have := congrArg (fun f : Action.ofMulAction G2 G2 ⟶ _ => f.hom.hom (1 : G2)) h1
    change (1 : G2) * Multiplicative.ofAdd 1 = 1 at this
    exact absurd this (by decide)
  obtain ⟨y⟩ := hne
  let t : Action.ofMulAction G2 PUnit ⟶ Action.ofMulAction G2 G2 :=
    e.functor.preimage (TypeCat.ofHom fun _ => y)
  have h := congrArg (fun f => f.hom PUnit.unit) (t.comm (Multiplicative.ofAdd 1))
  obtain ⟨a, ha⟩ : ∃ a : G2, t.hom.hom PUnit.unit = a := ⟨_, rfl⟩
  have h' : a = Multiplicative.ofAdd 1 * a := by rw [← ha]; exact h
  exact absurd (mul_right_cancel (h'.symm.trans (one_mul a).symm)) (by decide)⟩

end AppendixC

end Invariance
