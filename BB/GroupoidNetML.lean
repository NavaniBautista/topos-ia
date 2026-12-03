/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidSplitPi

/-!
# Belfiore–Bennequin, Theorem 2.3 over the poset of a network, assembled (plan, phase 3, M6)

The analogue of `GrpdML` over a preorder `P` (the poset of a network): contexts are diagrams of
groupoids `Pᵒᵖ ⥤ Grpd`, and **types are split types** (`DSplit`: levelwise normal cleavages commuting
with the restrictions). `NetML` collects the Martin-Löf structure of Arndt–Kapulkin on them:

* split types contain the identities, compose (`Σ`) and are stable under substitution;
* condition (1), levelwise: trivial cofibrations are stable under pullback along types;
* `Π`: `Π_p q` with evaluation and abstraction (β, η: the right adjoint of `p^★`, `GroupoidDiagPi`),
  and **`Π_p q ⟶ B` is again split** (`dpiSplit`);
* identity types: `Id ∘ r = Δ`, the endpoints are split (canonically, without choices), `r` is a
  trivial cofibration levelwise, and `J` with its strict computation rule.

The syntax of type theory and its interpretation ([AK11, Thm 26]) are not formalized.
-/

open CategoryTheory Functor Opposite

namespace GroupoidModel

universe w

variable {P : Type w} [Preorder P]

/-- The identity cleavage. -/
def Cleavage.id {E : Type w} [Groupoid.{w} E] : Cleavage (𝟭 E) where
  lift x _ f := ⟨_, f, IsHomLift.of_fac' _ _ _ rfl rfl (by simp)⟩
  normal_y _ _ _ he hf := by subst hf he; rfl
  normal_κ _ _ _ he hf := by subst hf he; rfl

/-- **The identity is a split type.** -/
def DSplit.id (E : GDiag P) : DSplit (𝟙 E) where
  cl _ := Cleavage.id
  res_y _ _ _ _ := rfl
  res_κ _ _ _ _ := (eqToHom_comp_heq _ _).symm

/-- **Theorem 2.3 over the network**: the Martin-Löf structure of Arndt–Kapulkin on diagrams of
groupoids over `P`, with split types. -/
structure NetML (P : Type w) [Preorder P] : Prop where
  type_id : ∀ E : GDiag P, Nonempty (DSplit (𝟙 E))
  sigma : ∀ {E B C : GDiag P} {p : E ⟶ B} {q : B ⟶ C}, DSplit p → DSplit q → Nonempty (DSplit (p ≫ q))
  subst : ∀ {E B A : GDiag P} {p : E ⟶ B} (f : A ⟶ B), DSplit p → Nonempty (DSplit (pbDiagFst p f))
  ak1 : ∀ {E B A : GDiag P} {p : E ⟶ B} {i : A ⟶ B}, DSplit p →
    (∀ x, IsCofibration (i.app x) ∧ (i.app x).IsEquivalence) →
    ∀ x, IsCofibration (pbSnd (p := p.app x) (f := i.app x)) ∧
      (pbSnd (p := p.app x) (f := i.app x)).IsEquivalence
  pi_type : ∀ {E B X : GDiag P} {p : E ⟶ B} {q : X ⟶ E} [∀ y : Pᵒᵖ, (p.app y).IsPreFibered],
    DSplit p → DSplit q → Nonempty (DSplit (dpiProj p q))
  pi_universal : ∀ {E B X Z : GDiag P} {p : E ⟶ B} {q : X ⟶ E} [∀ y : Pᵒᵖ, (p.app y).IsPreFibered]
    (H : Z ⟶ dpiDiag p q) (G : pbDiag p (H ≫ dpiProj p q) ⟶ X) (hG : G ≫ q = pbDiagSnd p _),
    dpiEvOf H = G → H = dpiLam p q G hG
  pi_eta : ∀ {E B X Z : GDiag P} {p : E ⟶ B} {q : X ⟶ E} [∀ y : Pᵒᵖ, (p.app y).IsPreFibered]
    (H : Z ⟶ dpiDiag p q), dpiLam p q (dpiEvOf H) (dpiEvOf_over H) = H
  id_refl : ∀ {E B : GDiag P} (p : E ⟶ B),
    vreflDiag p ≫ vendpointsDiag p = pbDiagLift (𝟙 E) (𝟙 E) rfl
  id_type : ∀ {E B : GDiag P} (p : E ⟶ B), Nonempty (DSplit (vendpointsDiag p))
  id_triv : ∀ {E B : GDiag P} (p : E ⟶ B) (x : Pᵒᵖ),
    IsCofibration (vrefl (p.app x)) ∧ (vrefl (p.app x)).IsEquivalence
  J : ∀ {E B X : GDiag P} {p : E ⟶ B} {q : X ⟶ vpathDiag p} (s : DSplit q) (d : E ⟶ X)
    (hd : d ≫ q = vreflDiag p), dvJ s d hd ≫ q = 𝟙 _ ∧ vreflDiag p ≫ dvJ s d hd = d

/-- **Theorem 2.3 over the poset of a network**, for split types. -/
theorem netML : NetML P where
  type_id E := ⟨DSplit.id E⟩
  sigma sp sq := ⟨sp.comp sq⟩
  subst f sp := ⟨sp.pullback f⟩
  ak1 sp hi x := by
    have := (hi x).2
    exact trivialCofibration_pullback ((sp.cl (unop x)).isIsofibration) (hi x).1
  pi_type sp sq := ⟨dpiSplit sp sq⟩
  pi_universal H G hG h := dpiLam_unique H G hG h
  pi_eta H := dpiLam_ev H
  id_refl p := vreflDiag_vendpointsDiag p
  id_type p := ⟨vendpointsDiag_split p⟩
  id_triv p x := vrefl_trivial p x
  J s d hd := ⟨dvJ_section s d hd, vreflDiag_dvJ s d hd⟩

end GroupoidModel
