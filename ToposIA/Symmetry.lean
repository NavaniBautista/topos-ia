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
every non-input layer commutes with the action (`N.f b (N.w b) (k • ins) = k • N.f b (N.w b) ins`)
and the inputs of `k • ω` are `k` applied to the inputs of `ω`. Convolutions and translations are
the standard example (`Invariance.translation_invariant_iff_conv`).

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

variable {G : Γ} {Ω : Type*} (N : Net G Ω)

section Equivariant

variable {K : Type*} [Group K] [MulAction K Ω] [∀ b, MulAction K (N.E b)]
  (hf : ∀ b, ¬ Input b → ∀ (k : K) (ins : ∀ b' : {b' // G.adj b' b}, N.E b'.1),
    N.f b (N.w b) (fun b' => k • ins b') = k • N.f b (N.w b) ins)
  (hε : ∀ (k : K) ω b (hb : Input b), N.ε (k • ω) b hb = k • N.ε ω b hb)
include hf hε

/-- **The forward pass commutes with the symmetry.** -/
theorem run_smul (k : K) (ω : Ω) (b : G.V) :
    val (run N (k • ω)) b = k • val (run N ω) b :=
  congrFun (val_run_eq N (ξ := fun b => k • val (run N ω) b)
    (fun b hb => by simp only; rw [run_globalEq N ω b hb, ← hf b hb])
    fun b hb => by
      rw [hε]; exact congrArg (k • ·) (congrFun (congrFun (run_inputs N ω) b) hb)) b

/-- The states of every point are invariant under the symmetry. -/
theorem states_smul (k : K) (y : X G) (ω ω' : Ω) :
    states N y (k • ω) (k • ω') ↔ states N y ω ω' := by
  change obs N y _ = obs N y _ ↔ obs N y _ = obs N y _
  rw [obs_eq_iff, obs_eq_iff]
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  rw [run_smul N hf hε, run_smul N hf hε, smul_left_cancel_iff]

/-- **What a point decides is stable under the symmetry.** -/
theorem decided_smul (k : K) {y : X G} {P : Set Ω} (hP : Decided N y P) :
    Decided N y (k • P) := by
  rw [decided_iff_separates] at hP ⊢
  rintro _ ω' ⟨a, ha, rfl⟩ hω' e
  have hb : k⁻¹ • ω' ∉ P := fun hb => hω' ⟨_, hb, smul_inv_smul k ω'⟩
  rw [← smul_inv_smul k ω'] at e
  exact hP a _ ha hb ((states_smul N hf hε k y a _).1 e)

end Equivariant

/-- **An invariant point decides only invariant propositions.** If the observable of `y` does not
change under the action (`obs y (k • ω) = obs y ω`), every proposition decided at `y` is an
`K`-invariant set. -/
theorem decided_invariant {K : Type*} [Group K] [MulAction K Ω] {y : X G}
    (hinv : ∀ (k : K) ω, obs N y (k • ω) = obs N y ω) {P : Set Ω} (hP : Decided N y P) :
    P ∈ Invariance.invariantSets K Ω := by
  rw [Invariance.mem_invariantSets]
  intro k ω hω
  rw [← (decided_iff_saturated N y P).1 hP]
  exact ⟨ω, hω, (hinv k ω).symm⟩

end Γ
