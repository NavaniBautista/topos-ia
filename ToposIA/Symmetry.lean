/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Gluing
import ToposIA.Logic
import ToposIA.Invariance
import Mathlib.Tactic.Set

/-!
# Symmetry: equivariant networks

A group `K` acts on the samples and on every activity space. The network is **equivariant** when
every non-input layer commutes with the action (`f b (w b) (k • ins) = k • f b (w b) ins`) and the
inputs of `k • ω` are `k` applied to the inputs of `ω`. Convolutions and translations are the
standard example (`Invariance.translation_invariant_iff_conv`).

* `run_smul`: the forward pass of `k • ω` is `k` applied to the forward pass of `ω` (by uniqueness
  of the section);
* `states_smul`: the states of every point of the site are invariant under `K`;
* `decided_smul`: **what a point decides is stable under the symmetry**: if `y` decides `P`, it
  decides `k • P`;
* `decided_invariant`: if moreover the observable of `y` is invariant (e.g. after global pooling),
  every proposition that `y` decides is an invariant set, an element of the Boolean algebra of
  `K`-sets (`Invariance.invariantSets`).
-/

open CategoryTheory Pointwise

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} (ε : Ω → ∀ b, Input b → E b)

section Equivariant

variable {K : Type*} [Group K] [MulAction K Ω] [∀ b, MulAction K (E b)]
  (hf : ∀ b, ¬ Input b → ∀ (k : K) (ins : ∀ b' : {b' // G.adj b' b}, E b'.1),
    f b (w b) (fun b' => k • ins b') = k • f b (w b) ins)
  (hε : ∀ (k : K) ω b (hb : Input b), ε (k • ω) b hb = k • ε ω b hb)
include hf hε

/-- **The forward pass commutes with the symmetry.** -/
theorem run_smul (k : K) (ω : Ω) (b : G.V) :
    val (run f w ε (k • ω)) b = k • val (run f w ε ω) b :=
  congrFun (val_run_eq f w ε (ξ := fun b => k • val (run f w ε ω) b)
    (fun b hb => by simp only; rw [run_globalEq f w ε ω b hb, ← hf b hb])
    fun b hb => by
      rw [hε]; exact congrArg (k • ·) (congrFun (congrFun (run_inputs f w ε ω) b) hb)) b

/-- The states of every point are invariant under the symmetry. -/
theorem states_smul (k : K) (y : X G) (ω ω' : Ω) :
    states f w ε y (k • ω) (k • ω') ↔ states f w ε y ω ω' := by
  change obs f w ε y _ = obs f w ε y _ ↔ obs f w ε y _ = obs f w ε y _
  rw [obs_eq_iff, obs_eq_iff]
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  rw [run_smul f w ε hf hε, run_smul f w ε hf hε, smul_left_cancel_iff]

/-- **What a point decides is stable under the symmetry.** -/
theorem decided_smul (k : K) {y : X G} {P : Set Ω} (hP : Decided f w ε y P) :
    Decided f w ε y (k • P) := by
  rw [decided_iff_separates] at hP ⊢
  rintro _ ω' ⟨a, ha, rfl⟩ hω' e
  have hb : k⁻¹ • ω' ∉ P := fun hb => hω' ⟨_, hb, smul_inv_smul k ω'⟩
  rw [← smul_inv_smul k ω'] at e
  exact hP a _ ha hb ((states_smul f w ε hf hε k y a _).1 e)

end Equivariant

/-- **An invariant point decides only invariant propositions.** If the observable of `y` does not
change under the action (`obs y (k • ω) = obs y ω`), every proposition decided at `y` is an
`K`-invariant set. -/
theorem decided_invariant {K : Type*} [Group K] [MulAction K Ω] {y : X G}
    (hinv : ∀ (k : K) ω, obs f w ε y (k • ω) = obs f w ε y ω) {P : Set Ω} (hP : Decided f w ε y P) :
    P ∈ Invariance.invariantSets K Ω := by
  rw [Invariance.mem_invariantSets]
  intro k ω hω
  rw [← (decided_iff_saturated f w ε y P).1 hP]
  exact ⟨ω, hω, (hinv k ω).symm⟩

end Γ
