/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Gluing
import ToposIA.Learning
import ToposIA.Invariance
import Mathlib.Tactic.Set

/-!
# Symmetry: equivariant networks

A group `H` acts on the samples and on every activity space. The network is **equivariant** when
every non-input layer commutes with the action (`f b (w b) (h • ins) = h • f b (w b) ins`) and the
inputs of `h • ω` are `h` applied to the inputs of `ω`. Convolutions and translations are the
standard example (`Invariance.translation_invariant_iff_conv`).

* `run_smul`: the forward pass of `h • ω` is `h` applied to the forward pass of `ω` (by uniqueness
  of the section);
* `states_smul`: the states of every point of the site are invariant under `H`;
* `decided_smul`: **what a point decides is stable under the symmetry**: if `y` decides `P`, it
  decides `h • P`;
* `decided_invariant`: if moreover the observable of `y` is invariant (e.g. after global pooling),
  every proposition that `y` decides is an invariant set, an element of the Boolean algebra of
  `H`-sets (`Invariance.invariantSets`).
-/

open CategoryTheory Pointwise

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} (ε : Ω → ∀ b, Input b → E b)

section Equivariant

variable {H : Type*} [Group H] [MulAction H Ω] [∀ b, MulAction H (E b)]
  (hf : ∀ b, ¬ Input b → ∀ (h : H) (ins : ∀ b' : {b' // G.adj b' b}, E b'.1),
    f b (w b) (fun b' => h • ins b') = h • f b (w b) ins)
  (hε : ∀ (h : H) ω b (hb : Input b), ε (h • ω) b hb = h • ε ω b hb)
include hf hε

/-- **The forward pass commutes with the symmetry.** -/
theorem run_smul (h : H) (ω : Ω) (b : G.V) :
    val (run f w ε (h • ω)) b = h • val (run f w ε ω) b := by
  set ξ : ∀ b, E b := fun b => h • val (run f w ε ω) b
  have hξ : GlobalEq f w ξ := by
    intro b hb
    simp only [ξ]
    rw [run_globalEq f w ε ω b hb, ← hf b hb]
  set s := (sectionsEquiv (f := f) (w := w)).symm ⟨ξ, hξ⟩
  have hs : val s = ξ :=
    congrArg Subtype.val ((sectionsEquiv (f := f) (w := w)).apply_symm_apply ⟨ξ, hξ⟩)
  have hin : inputs s = ε (h • ω) := by
    funext b hb
    change val s b = _
    rw [hs, hε]
    simp only [ξ]
    congr 1
    exact congrFun (congrFun (run_inputs f w ε ω) b) hb
  have := (section_input_unique (f := f) (w := w) (ε (h • ω))).unique (run_inputs f w ε (h • ω)) hin
  rw [this, hs]

/-- The states of every point are invariant under the symmetry. -/
theorem states_smul (h : H) (y : X G) (ω ω' : Ω) :
    states f w ε y (h • ω) (h • ω') ↔ states f w ε y ω ω' := by
  change obs f w ε y _ = obs f w ε y _ ↔ obs f w ε y _ = obs f w ε y _
  rw [obs_eq_iff, obs_eq_iff]
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  rw [run_smul f w ε hf hε, run_smul f w ε hf hε, smul_left_cancel_iff]

/-- **What a point decides is stable under the symmetry.** -/
theorem decided_smul (h : H) {y : X G} {P : Set Ω} (hP : Decided f w ε y P) :
    Decided f w ε y (h • P) := by
  rw [decided_iff_separates] at hP ⊢
  rintro _ ω' ⟨a, ha, rfl⟩ hω' e
  have hb : h⁻¹ • ω' ∉ P := fun hb => hω' ⟨_, hb, smul_inv_smul h ω'⟩
  rw [← smul_inv_smul h ω'] at e
  exact hP a _ ha hb ((states_smul f w ε hf hε h y a _).1 e)

end Equivariant

/-- **An invariant point decides only invariant propositions.** If the observable of `y` does not
change under the action (`obs y (h • ω) = obs y ω`), every proposition decided at `y` is an
`H`-invariant set. -/
theorem decided_invariant {H : Type*} [Group H] [MulAction H Ω] {y : X G}
    (hinv : ∀ (h : H) ω, obs f w ε y (h • ω) = obs f w ε y ω) {P : Set Ω} (hP : Decided f w ε y P) :
    P ∈ Invariance.invariantSets H Ω := by
  rw [Invariance.mem_invariantSets]
  intro h ω hω
  rw [← (decided_iff_saturated f w ε y P).1 hP]
  exact ⟨ω, hω, (hinv h ω).symm⟩

end Γ
