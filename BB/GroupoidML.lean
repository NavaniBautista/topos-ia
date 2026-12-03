/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidId

/-!
# Belfiore–Bennequin, Theorem 2.3 for groupoids, assembled (plan, phase 3, milestone M5)

The paper (p. 42) obtains the Martin-Löf structure from Arndt–Kapulkin [AK11, Thm 26]: a model category
in which (1) trivial cofibrations are stable under pullback along fibrations and (2) pullback along a
fibration has a right adjoint `Π_f`, with identity types given by path objects. For small groupoids
(canonical model structure: fibrations = isofibrations, cofibrations = injective on objects,
weak equivalences = equivalences) all the pieces are now proved; `GrpdML` collects them, with the
canonical choices of this development:

* types are the isofibrations; they contain the identities, compose (`Σ`) and are stable under the
  strict pullback (substitution) — `GroupoidModel.lean`, milestones M1–M2;
* condition (1) — `GroupoidModel.lean`, milestone M5;
* `Π` (`GroupoidPi.lean`, milestone M3): `Π_p q` with evaluation and abstraction, β and η (so evaluation
  is universal: the right adjoint of condition (2), pointwise), and `Π_p q ⥤ B` is a type;
* identity types in context with `J` (`GroupoidId.lean`, milestone M4 in context): `Id ∘ r = Δ`, the
  endpoints form a type, `r` is a trivial cofibration, and `J(d)` is a section with `J(d) ∘ r = d`.

What remains of Thm 2.3 is the lift from a point to the poset of the network (milestone M6). The
syntax of type theory and its interpretation (the content of [AK11, Thm 26]) are not formalized.
-/

open CategoryTheory Functor

namespace GroupoidModel

universe w

/-- **The Martin-Löf structure of Arndt–Kapulkin on small groupoids**, with the canonical choices of
this development. -/
structure GrpdML : Prop where
  /-- The identities are types. -/
  type_id : ∀ {E : Type w} [Groupoid.{w} E], IsIsofibration (𝟭 E)
  /-- `Σ`: types compose. -/
  sigma : ∀ {E B C : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} C] {p : E ⥤ B}
    {q : B ⥤ C}, IsIsofibration p → IsIsofibration q → IsIsofibration (p ⋙ q)
  /-- Substitution: the strict pullback of a type is a type. -/
  subst : ∀ {E B A : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} A] {p : E ⥤ B}
    (f : A ⥤ B), IsIsofibration p → IsIsofibration (pbFst (p := p) (f := f))
  /-- First condition of Arndt–Kapulkin: trivial cofibrations are stable under pullback along types. -/
  ak1 : ∀ {E B A : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} A] {p : E ⥤ B}
    {i : A ⥤ B}, IsIsofibration p → IsCofibration i → i.IsEquivalence →
    IsCofibration (pbSnd (p := p) (f := i)) ∧ (pbSnd (p := p) (f := i)).IsEquivalence
  /-- `Π` preserves types. -/
  pi_type : ∀ {E B X : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] (p : E ⥤ B)
    (q : X ⥤ E) [p.IsPreFibered] [q.IsPreFibered], IsIsofibration (piProj (p := p) (q := q))
  /-- `Π`, β-rule. -/
  pi_beta : ∀ {E B X Z : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] [Groupoid.{w} Z]
    {p : E ⥤ B} {q : X ⥤ E} [p.IsPreFibered] {z : Z ⥤ B} (G : Pb p z ⥤ X) (hG : G ⋙ q = pbSnd),
    piMap (piLam G hG) (piLam_proj G hG) ⋙ piEv = G
  /-- `Π`, η-rule (with β: evaluation is universal, the right adjoint of condition (2)). -/
  pi_eta : ∀ {E B X Z : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] [Groupoid.{w} Z]
    {p : E ⥤ B} {q : X ⥤ E} [p.IsPreFibered] (H : Z ⥤ PiObj p q),
    piLam (piMap H rfl ⋙ piEv) (piEv_map_over H) = H
  /-- Identity types: `Id ∘ r = Δ`. -/
  id_refl : ∀ {E B : Type w} [Groupoid.{w} E] [Groupoid.{w} B] (p : E ⥤ B),
    vrefl p ⋙ vendpoints p = vdiag p
  /-- Identity types are types. -/
  id_type : ∀ {E B : Type w} [Groupoid.{w} E] [Groupoid.{w} B] (p : E ⥤ B),
    IsIsofibration (vendpoints p)
  /-- Reflexivity is a trivial cofibration. -/
  id_triv : ∀ {E B : Type w} [Groupoid.{w} E] [Groupoid.{w} B] (p : E ⥤ B),
    IsCofibration (vrefl p) ∧ (vrefl p).IsEquivalence
  /-- The eliminator `J` and its computation rule. -/
  J : ∀ {E B X : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] {p : E ⥤ B}
    {q : X ⥤ VPath p} (hq : IsIsofibration q) (d : E ⥤ X) (hd : d ⋙ q = vrefl p),
    vJ hq d hd ⋙ q = 𝟭 (VPath p) ∧ vrefl p ⋙ vJ hq d hd = d

/-- **Theorem 2.3 for groupoids (over a point)**: the small groupoids carry the Martin-Löf structure of
Arndt–Kapulkin. -/
theorem grpdML : GrpdML.{w} where
  type_id := isIsofibration_id
  sigma hp hq := hp.comp hq
  subst f hp := IsIsofibration.pullback (f := f) hp
  ak1 hp hi hI := by
    have := hI
    exact trivialCofibration_pullback hp hi
  pi_type _ _ _ _ := piProj_isIsofibration
  pi_beta G hG := piEv_lam G hG
  pi_eta H := piLam_ev H
  id_refl p := vendpoints_vrefl p
  id_type p := vendpoints_isIsofibration p
  id_triv p := ⟨vrefl_injective p, (vreflEquiv p).isEquivalence_functor⟩
  J hq d hd := ⟨vJ_section hq d hd, vrefl_vJ hq d hd⟩

end GroupoidModel
