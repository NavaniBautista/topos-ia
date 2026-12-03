/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin §2.4, Lemmas 2.5–2.7: fibrant objects of the injective (left Lurie) structure

For `M = Set` and three small categories `C`, the paper characterizes the fibrant objects of the
left Lurie model structure on `Set^{Cᵒᵖ}`. Its proofs show that `F` is fibrant iff every morphism
`H → F` extends along every morphism `H → H'` that is injective in each component (the trivial
cofibrations used in the proofs). That extension property is what is formalized here (`Fibrant`).

* **Lemma 2.5** (`lemma_2_5`), `C = (1 → 0)`, `F : F₀ → F₁` (the topos of Shadoks): fibrant iff
  `F₀ ≠ ∅` and `f` is surjective.
* **Lemma 2.6** (`lemma_2_6`), confluence `1 → 0 ← 2`, `F = (f₁ : F₀ → F₁, f₂ : F₀ → F₂)`: fibrant
  iff `F₀ ≠ ∅` and `(f₁, f₂) : F₀ → F₁ × F₂` is surjective.
* **Lemma 2.7** (`lemma_2_7`), divergence `1 ← 0 → 2`, `F = (f₁ : F₁ → F₀, f₂ : F₂ → F₀)`: fibrant
  iff `F₀ ≠ ∅` and `f₁`, `f₂` are surjective.

Lemma 2.5 states the condition `F₀ ≠ ∅`. Lemmas 2.6 and 2.7 omit it, but it is necessary: take
`H = ∅`, `H' = point`. Without it the empty diagram would be fibrant.
-/

open Function

namespace Lurie

open scoped Classical in
/-- Extend `u : α → γ` along an injection `η : α → β`, with default values `d` off the image. -/
noncomputable def extend {α β γ : Type*} (η : α → β) (u : α → γ) (d : β → γ) (b : β) : γ :=
  if h : ∃ a, η a = b then u h.choose else d b

lemma extend_apply {α β γ : Type*} {η : α → β} (hη : Injective η) (u : α → γ) (d : β → γ) (a : α) :
    extend η u d (η a) = u a := by
  have h : ∃ a', η a' = η a := ⟨a, rfl⟩
  rw [extend, dif_pos h, hη h.choose_spec]

lemma extend_of_not {α β γ : Type*} {η : α → β} (u : α → γ) (d : β → γ) {b : β}
    (hb : ¬ ∃ a, η a = b) : extend η u d b = d b := by rw [extend, dif_neg hb]

/-! ## Lemma 2.5: the arrow `1 → 0` -/

/-- A presheaf on `1 → 0`: a map `a : A₀ → A₁`. -/
structure Arr where
  /-- The value at `0`. -/
  A₀ : Type
  /-- The value at `1`. -/
  A₁ : Type
  /-- The restriction along `1 → 0`. -/
  a : A₀ → A₁

/-- Natural transformations. -/
structure Arr.Hom (H F : Arr) where
  /-- The component at `0`. -/
  f₀ : H.A₀ → F.A₀
  /-- The component at `1`. -/
  f₁ : H.A₁ → F.A₁
  comm : ∀ x, F.a (f₀ x) = f₁ (H.a x)

/-- Fibrant: every `H → F` extends along every componentwise-injective `H → H'`. -/
def Arr.Fibrant (F : Arr) : Prop :=
  ∀ (H H' : Arr) (η : Arr.Hom H H'), Injective η.f₀ → Injective η.f₁ → ∀ u : Arr.Hom H F,
    ∃ u' : Arr.Hom H' F, (∀ x, u'.f₀ (η.f₀ x) = u.f₀ x) ∧ ∀ x, u'.f₁ (η.f₁ x) = u.f₁ x

/-- **Lemma 2.5**: the fibrant objects are the surjective maps with non-empty source. -/
theorem lemma_2_5 (F : Arr) : F.Fibrant ↔ Nonempty F.A₀ ∧ Surjective F.a := by
  constructor
  · intro h
    obtain ⟨u', -⟩ := h ⟨Empty, Empty, Empty.elim⟩ ⟨Unit, Unit, id⟩
      ⟨Empty.elim, Empty.elim, fun x => x.elim⟩ (fun x => x.elim) (fun x => x.elim)
      ⟨Empty.elim, Empty.elim, fun x => x.elim⟩
    refine ⟨⟨u'.f₀ ()⟩, fun z => ?_⟩
    obtain ⟨u', -, h₁⟩ := h ⟨Empty, Unit, Empty.elim⟩ ⟨Unit, Unit, id⟩
      ⟨Empty.elim, id, fun x => x.elim⟩ (fun x => x.elim) injective_id
      ⟨Empty.elim, fun _ => z, fun x => x.elim⟩
    exact ⟨u'.f₀ (), (u'.comm ()).trans (h₁ ())⟩
  · rintro ⟨⟨y₀⟩, hs⟩ H H' η h₀ h₁ u
    let g₁ := extend η.f₁ u.f₁ fun _ => F.a y₀
    refine ⟨⟨extend η.f₀ u.f₀ fun x => (hs (g₁ (H'.a x))).choose, g₁, fun x => ?_⟩,
      fun x => extend_apply h₀ u.f₀ (fun x => (hs (g₁ (H'.a x))).choose) x,
      fun x => extend_apply h₁ u.f₁ (fun _ => F.a y₀) x⟩
    by_cases hx : ∃ a, η.f₀ a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [extend_apply h₀, u.comm, η.comm]
      exact (extend_apply h₁ u.f₁ (fun _ => F.a y₀) _).symm
    · rw [extend_of_not _ _ hx]; exact (hs _).choose_spec

/-! ## Lemma 2.6: the confluence `1 → 0 ← 2` (contravariant: `F₀ → F₁`, `F₀ → F₂`) -/

/-- A presheaf on the confluence `1 → 0 ← 2`: maps `a₁ : A₀ → A₁` and `a₂ : A₀ → A₂`. -/
structure Conf where
  /-- The value at `0`. -/
  A₀ : Type
  /-- The value at `1`. -/
  A₁ : Type
  /-- The value at `2`. -/
  A₂ : Type
  /-- The restriction along `1 → 0`. -/
  a₁ : A₀ → A₁
  /-- The restriction along `2 → 0`. -/
  a₂ : A₀ → A₂

/-- Natural transformations. -/
structure Conf.Hom (H F : Conf) where
  /-- The component at `0`. -/
  f₀ : H.A₀ → F.A₀
  /-- The component at `1`. -/
  f₁ : H.A₁ → F.A₁
  /-- The component at `2`. -/
  f₂ : H.A₂ → F.A₂
  c₁ : ∀ x, F.a₁ (f₀ x) = f₁ (H.a₁ x)
  c₂ : ∀ x, F.a₂ (f₀ x) = f₂ (H.a₂ x)

/-- Fibrant: every `H → F` extends along every componentwise-injective `H → H'`. -/
def Conf.Fibrant (F : Conf) : Prop :=
  ∀ (H H' : Conf) (η : Conf.Hom H H'), Injective η.f₀ → Injective η.f₁ → Injective η.f₂ →
    ∀ u : Conf.Hom H F, ∃ u' : Conf.Hom H' F, (∀ x, u'.f₀ (η.f₀ x) = u.f₀ x) ∧
      (∀ x, u'.f₁ (η.f₁ x) = u.f₁ x) ∧ ∀ x, u'.f₂ (η.f₂ x) = u.f₂ x

/-- **Lemma 2.6**: fibrant iff `F₀ ≠ ∅` and `(f₁, f₂) : F₀ → F₁ × F₂` is surjective. -/
theorem lemma_2_6 (F : Conf) :
    F.Fibrant ↔ Nonempty F.A₀ ∧ Surjective fun y => (F.a₁ y, F.a₂ y) := by
  constructor
  · intro h
    obtain ⟨u', -⟩ := h ⟨Empty, Empty, Empty, Empty.elim, Empty.elim⟩ ⟨Unit, Unit, Unit, id, id⟩
      ⟨Empty.elim, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim⟩
      (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
      ⟨Empty.elim, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim⟩
    refine ⟨⟨u'.f₀ ()⟩, fun ⟨z₁, z₂⟩ => ?_⟩
    obtain ⟨u', -, h₁, h₂⟩ :=
        h ⟨Empty, Unit, Unit, Empty.elim, Empty.elim⟩ ⟨Unit, Unit, Unit, id, id⟩
      ⟨Empty.elim, id, id, fun x => x.elim, fun x => x.elim⟩ (fun x => x.elim) injective_id
      injective_id ⟨Empty.elim, fun _ => z₁, fun _ => z₂, fun x => x.elim, fun x => x.elim⟩
    exact ⟨u'.f₀ (), Prod.ext ((u'.c₁ ()).trans (h₁ ())) ((u'.c₂ ()).trans (h₂ ()))⟩
  · rintro ⟨⟨y₀⟩, hs⟩ H H' η h₀ h₁ h₂ u
    let g₁ := extend η.f₁ u.f₁ fun _ => F.a₁ y₀
    let g₂ := extend η.f₂ u.f₂ fun _ => F.a₂ y₀
    let p := fun x => (hs (g₁ (H'.a₁ x), g₂ (H'.a₂ x))).choose
    have hp : ∀ x, F.a₁ (p x) = g₁ (H'.a₁ x) ∧ F.a₂ (p x) = g₂ (H'.a₂ x) := fun x =>
      Prod.ext_iff.1 (hs _).choose_spec
    refine ⟨⟨extend η.f₀ u.f₀ p, g₁, g₂, fun x => ?_, fun x => ?_⟩,
      fun x => extend_apply h₀ u.f₀ p x, fun x => extend_apply h₁ u.f₁ (fun _ => F.a₁ y₀) x,
      fun x => extend_apply h₂ u.f₂ (fun _ => F.a₂ y₀) x⟩ <;>
      by_cases hx : ∃ a, η.f₀ a = x
    · obtain ⟨a, rfl⟩ := hx; rw [extend_apply h₀, u.c₁, η.c₁]
      exact (extend_apply h₁ u.f₁ (fun _ => F.a₁ y₀) _).symm
    · rw [extend_of_not _ _ hx]; exact (hp x).1
    · obtain ⟨a, rfl⟩ := hx; rw [extend_apply h₀, u.c₂, η.c₂]
      exact (extend_apply h₂ u.f₂ (fun _ => F.a₂ y₀) _).symm
    · rw [extend_of_not _ _ hx]; exact (hp x).2

/-! ## Lemma 2.7: the divergence `1 ← 0 → 2` (contravariant: `F₁ → F₀`, `F₂ → F₀`) -/

/-- A presheaf on the divergence `1 ← 0 → 2`: maps `a₁ : A₁ → A₀` and `a₂ : A₂ → A₀`. -/
structure Div where
  /-- The value at `0`. -/
  A₀ : Type
  /-- The value at `1`. -/
  A₁ : Type
  /-- The value at `2`. -/
  A₂ : Type
  /-- The restriction along `0 → 1`. -/
  a₁ : A₁ → A₀
  /-- The restriction along `0 → 2`. -/
  a₂ : A₂ → A₀

/-- Natural transformations. -/
structure Div.Hom (H F : Div) where
  /-- The component at `0`. -/
  f₀ : H.A₀ → F.A₀
  /-- The component at `1`. -/
  f₁ : H.A₁ → F.A₁
  /-- The component at `2`. -/
  f₂ : H.A₂ → F.A₂
  c₁ : ∀ x, F.a₁ (f₁ x) = f₀ (H.a₁ x)
  c₂ : ∀ x, F.a₂ (f₂ x) = f₀ (H.a₂ x)

/-- Fibrant: every `H → F` extends along every componentwise-injective `H → H'`. -/
def Div.Fibrant (F : Div) : Prop :=
  ∀ (H H' : Div) (η : Div.Hom H H'), Injective η.f₀ → Injective η.f₁ → Injective η.f₂ →
    ∀ u : Div.Hom H F, ∃ u' : Div.Hom H' F, (∀ x, u'.f₀ (η.f₀ x) = u.f₀ x) ∧
      (∀ x, u'.f₁ (η.f₁ x) = u.f₁ x) ∧ ∀ x, u'.f₂ (η.f₂ x) = u.f₂ x

/-- **Lemma 2.7**: fibrant iff `F₀ ≠ ∅` and `f₁`, `f₂` are (separately) surjective. -/
theorem lemma_2_7 (F : Div) :
    F.Fibrant ↔ Nonempty F.A₀ ∧ Surjective F.a₁ ∧ Surjective F.a₂ := by
  constructor
  · intro h
    obtain ⟨u', -⟩ := h ⟨Empty, Empty, Empty, Empty.elim, Empty.elim⟩ ⟨Unit, Empty, Empty,
      Empty.elim, Empty.elim⟩ ⟨Empty.elim, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim⟩
      (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
      ⟨Empty.elim, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim⟩
    refine ⟨⟨u'.f₀ ()⟩, fun z => ?_, fun z => ?_⟩
    · obtain ⟨u', h₀, -⟩ := h ⟨Unit, Empty, Empty, Empty.elim, Empty.elim⟩
        ⟨Unit, Unit, Empty, id, Empty.elim⟩ ⟨id, Empty.elim, Empty.elim, fun x => x.elim,
        fun x => x.elim⟩ injective_id (fun x => x.elim) (fun x => x.elim)
        ⟨fun _ => z, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim⟩
      exact ⟨u'.f₁ (), (u'.c₁ ()).trans (h₀ ())⟩
    · obtain ⟨u', h₀, -⟩ := h ⟨Unit, Empty, Empty, Empty.elim, Empty.elim⟩
        ⟨Unit, Empty, Unit, Empty.elim, id⟩ ⟨id, Empty.elim, Empty.elim, fun x => x.elim,
        fun x => x.elim⟩ injective_id (fun x => x.elim) (fun x => x.elim)
        ⟨fun _ => z, Empty.elim, Empty.elim, fun x => x.elim, fun x => x.elim⟩
      exact ⟨u'.f₂ (), (u'.c₂ ()).trans (h₀ ())⟩
  · rintro ⟨⟨y₀⟩, hs₁, hs₂⟩ H H' η h₀ h₁ h₂ u
    let g₀ := extend η.f₀ u.f₀ fun _ => y₀
    refine ⟨⟨g₀, extend η.f₁ u.f₁ fun x => (hs₁ (g₀ (H'.a₁ x))).choose,
      extend η.f₂ u.f₂ fun x => (hs₂ (g₀ (H'.a₂ x))).choose, fun x => ?_, fun x => ?_⟩,
      fun x => extend_apply h₀ u.f₀ (fun _ => y₀) x,
      fun x => extend_apply h₁ u.f₁ (fun x => (hs₁ (g₀ (H'.a₁ x))).choose) x,
      fun x => extend_apply h₂ u.f₂ (fun x => (hs₂ (g₀ (H'.a₂ x))).choose) x⟩
    · by_cases hx : ∃ a, η.f₁ a = x
      · obtain ⟨a, rfl⟩ := hx; rw [extend_apply h₁, u.c₁, η.c₁]
        exact (extend_apply h₀ u.f₀ (fun _ => y₀) _).symm
      · rw [extend_of_not _ _ hx]; exact (hs₁ _).choose_spec
    · by_cases hx : ∃ a, η.f₂ a = x
      · obtain ⟨a, rfl⟩ := hx; rw [extend_apply h₂, u.c₂, η.c₂]
        exact (extend_apply h₀ u.f₀ (fun _ => y₀) _).symm
      · rw [extend_of_not _ _ hx]; exact (hs₂ _).choose_spec

end Lurie
