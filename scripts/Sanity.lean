/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA

/-!
# Non-vacuity witnesses (verification V7)

For every main theorem with hypotheses, a concrete instance where the hypotheses hold. A theorem whose
hypotheses can never hold is vacuously true; these examples rule that out.
-/

open CategoryTheory Γ Γ.XorNet

/-- `topos_ia` on the network `data xor noise` with the uniform law. -/
example := topos_ia (G := xn) f (fun _ => ()) ε isLaw_unif

/-- The full-support hypothesis of `decided_iff_mutualInfo` holds for the uniform law. -/
example : ∀ ω, 0 < unif ω := fun _ => by norm_num [unif]

/-- The two-tips hypothesis of `states_tang_two`, `entropy_tang_two`, `mutualInfo_tang`. -/
example : ∀ x, xn.adj x 2 ↔ x = 0 ∨ x = 1 := by decide

/-- The hypotheses of `run_eq_fwd` (inputs absorbed into the layer maps). -/
example : ∃ F : Bool × Bool → ∀ b, Unit → ({b' // xn.adj b' b} → Bool) → Bool,
    (∀ ω b, ¬ Input (G := xn) b → F ω b = f b) ∧
    (∀ ω b (hb : Input (G := xn) b) v ins, F ω b v ins = ε ω b hb) :=
  ⟨fun ω b v ins => if hb : Input (G := xn) b then ε ω b hb else f b v ins,
   fun _ _ hb => funext fun _ => funext fun _ => dif_neg hb,
   fun _ _ hb _ _ => dif_pos hb⟩

/-- `network_loss_contDiff` applied to a real-valued network on `xn` (layer maps = projections onto the
weight, scores = the activity itself): its hypotheses hold. -/
example := network_loss_contDiff (G := xn) (E := fun _ => ℝ) (W := fun _ => ℝ) (m := ⊤) (Ω := Bool) (K := 2)
  (fun _ _ v _ => v) (fun _ _ => contDiff_fst) 2 (fun _ x => x) (fun _ => contDiff_id) {true} 1 (.atom 0)

namespace Chain

/-- The network `0 → 1`. -/
def adj (x y : Fin 2) : Prop := x = 0 ∧ y = 1

instance : DecidableRel adj := by unfold adj; infer_instance

/-- The chain. -/
abbrev ch : Γ where
  V := Fin 2
  adj := adj
  no_loop := by unfold adj; decide
  directed a b h₁ h₂ := by
    have key : ∀ x y, adj x y → x < y := by unfold adj; decide
    have mono : ∀ {a b}, Relation.ReflTransGen adj a b → a ≤ b := fun h => by
      induction h with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans (key _ _ e).le
    exact le_antisymm (mono h₁) (mono h₂)

/-- Layer `1` copies layer `0`; the input layer `0` returns `false` (its map is never used). -/
def g (b : Fin 2) (_ : Unit) (ins : {b' // ch.adj b' b} → Bool) : Bool :=
  if h : b = 1 then ins ⟨0, h ▸ by decide⟩ else false

/-- **The hypotheses of `run_smul`** (finding of V7: the original statement also asked equivariance at the
input layers, whose maps are never used; here `g 0 = false` is not equivariant, so the original hypothesis
failed on the simplest equivariant network. It now asks it only for non-input layers): the permutations of `Bool` act on samples and activities, and the
copy layer is equivariant. -/
lemma g_equivariant : ∀ b, ¬ Input (G := ch) b → ∀ (h : Equiv.Perm Bool) (ins : {b' // ch.adj b' b} → Bool),
    g b () (fun b' => h • ins b') = h • g b () ins := by
  intro b hb h ins
  have : b = 1 := by revert b; decide
  subst this
  rfl

/-- … so `run_smul` applies: the run of `h • ω` is `h` applied to the run of `ω`. -/
example := run_smul (G := ch) (E := fun _ => Bool) g (fun _ => ()) (fun ω _ _ => ω) (H := Equiv.Perm Bool)
  g_equivariant (fun _ _ _ _ => rfl)

end Chain
