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
example := topos_ia net isLaw_unif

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

/-! ### BB with data (`ToposIA/SemanticFunctioning.lean`) -/

/-- The hypotheses of `crudeInfo_eq_one_iff` (a law charging every sample, a nonempty list of wanted
decisions) hold on `xn` with the uniform law. -/
example := crudeInfo_eq_one_iff net unif (fun _ => by norm_num [unif]) isLaw_unif.sum_one
  (lpt (G := xn) 2) (Finset.singleton_nonempty Q)

/-- The hypotheses of `CBH.not_strictConcave` (two distinct points outside `P`) hold. -/
example := CBH.not_strictConcave (P := (∅ : Set Bool)) (a := true) (b := false) (by simp) (by simp)
  (by decide) fun _ => 0

/-- The hypothesis `0 < m p T` of `CBH.dd_log_nonneg` holds. -/
example : 0 < CBH.m (fun _ : Bool => (1 : ℝ) / 2) Set.univ := by norm_num [CBH.m]

/-- The hypothesis of `sat_cond` (a decided conditioning proposition): the merge of `xn` decides `Q`. -/
example := sat_cond net decided_merge (∅ : Set (Bool × Bool))

/-- The hypothesis of `image_preimage_realized` (a set of realized activities). -/
example := image_preimage_realized net (le_refl (lpt (G := xn) 2))
  (subset_refl (Set.range (obs net (lpt (G := xn) 2))))

/-- Flipping both bits (any permutation of `Bool`, acting on both coordinates) preserves `d xor n`. -/
lemma xor_perm (h : Equiv.Perm Bool) (a b : Bool) : xor (h a) (h b) = xor a b := by
  have hi := h.injective
  cases a <;> cases b <;> cases ha : h true <;> cases hb : h false <;> simp_all

/-- The merge `2` decides `Q = "d xor n"`. -/
lemma decided_merge_Q : Decided net (lpt (G := xn) 2) Q := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have h2 := (obs_eq_iff net ω ω').1 e 2 le_rfl
  rw [run_2, run_2] at h2
  exact hω' (show xor ω'.1 ω'.2 = true by rw [← h2]; exact hω)

/-- **The hypotheses of `decided_invariant`** (S1.7): the permutations of `Bool`, acting on both bits
of a sample, do not change the state of the merge `2`, and the merge decides `Q`; so `Q` is
invariant. -/
example : Q ∈ Invariance.invariantSets (Equiv.Perm Bool) (Bool × Bool) :=
  decided_invariant net (K := Equiv.Perm Bool) (y := lpt (G := xn) 2)
    (fun h ω => (obs_eq_iff _ _ _).2 fun b hb => by
      obtain rfl := le_two hb
      rw [run_2, run_2]
      simp only [Prod.smul_fst, Prod.smul_snd, Equiv.Perm.smul_def]
      exact xor_perm h ω.1 ω.2)
    decided_merge_Q

namespace Chain

/-- The network `0 → 1`. -/
abbrev ch : Γ := ofEdges 2 [(0, 1)] (by decide)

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
example := run_smul (⟨fun _ => Bool, fun _ => Unit, g, fun _ => (), fun ω _ _ => ω⟩ : Net ch Bool)
  (K := Equiv.Perm Bool) g_equivariant (fun _ _ _ _ => rfl)

/-- A real layer that reads its inputs: `f b v ins = v * (1 + ∑ ins)`. -/
noncomputable def realLayer (b : Fin 2) (v : ℝ) (ins : {b' // ch.adj b' b} → ℝ) : ℝ :=
  v * (1 + ∑ b', ins b')

/-- **The differentiability hypothesis of `lemma_1_1` and `backprop`** (S1.7) holds for `realLayer`. -/
lemma realLayer_differentiable (b : Fin 2) :
    Differentiable ℝ fun p : ℝ × ({b' // ch.adj b' b} → ℝ) => realLayer b p.1 p.2 := by
  unfold realLayer; fun_prop

/-- … so `lemma_1_1` and `backprop` apply, from the weight of layer `0` to the output `1`. -/
example := lemma_1_1 (G := ch) (E := fun _ => ℝ) (W := fun _ => ℝ) (f := realLayer) (fun _ => 1)
  realLayer_differentiable 0 1

example := backprop (G := ch) (E := fun _ => ℝ) (W := fun _ => ℝ) (f := realLayer) (fun _ => 1)
  realLayer_differentiable 0 1 (F := id) differentiableAt_id

end Chain
