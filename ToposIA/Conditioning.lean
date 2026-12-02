/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Entropy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

/-!
# Conditioning reduces entropy

`H(Y | X) ≤ H(Y)`: averaging the entropies of the conditional laws gives at most the entropy of the
law (Jensen's inequality for the concave `t ↦ −t log t`). This is what makes the information of a
layer about a label grow up the site of a network (`ToposIA.Information`).
-/

open Finset Real

namespace Entropy

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype β] in
/-- The marginal of a joint mass. -/
lemma sum_mass_pair (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x, mass p (pair X Y) (x, y) = mass p Y y := by
  simp only [mass]
  rw [← Finset.sum_fiberwise (univ.filter fun ω => Y ω = y) X p]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω; simp [pair, and_comm]

/-- **Conditioning reduces entropy**: `X.H(Y) ≤ H(Y)` for every law `p`. -/
theorem avg_H_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (X : Ω → α) (Y : Ω → β) :
    avg p X (fun q => H q Y) ≤ H p Y := by
  unfold avg H
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hw0 : ∀ x ∈ (univ : Finset α), 0 ≤ mass p X x := fun x _ => mass_nonneg hp X x
  have hw1 : ∑ x ∈ (univ : Finset α), mass p X x = 1 := by rw [sum_mass, h1]
  have hmem : ∀ x ∈ (univ : Finset α), mass (cond p X x) Y y ∈ Set.Ici (0 : ℝ) := fun x _ => by
    refine Set.mem_Ici.2 (sum_nonneg fun ω _ => ?_)
    unfold cond; split_ifs
    · exact div_nonneg (hp ω) (mass_nonneg hp X x)
    · exact le_rfl
  have hJ := concaveOn_negMulLog.le_map_sum hw0 hw1 hmem
  simp only [smul_eq_mul] at hJ
  have hsum : ∑ x, mass p X x * mass (cond p X x) Y y = mass p Y y := by
    rw [← sum_mass_pair p X Y y]
    exact sum_congr rfl fun x _ => (mass_pair hp X Y x y).symm
  rw [hsum] at hJ
  exact hJ

omit [Fintype α] [DecidableEq α] in
/-- Averaged conditioning as a sum over samples. -/
lemma avg_eq_sum [Fintype α] [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) (f : (Ω → ℝ) → ℝ) :
    avg p X f = ∑ ω, p ω * f (cond p X (X ω)) := by
  unfold avg mass
  rw [← Finset.sum_fiberwise univ X (fun ω => p ω * f (cond p X (X ω)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.1 hω).2]

omit [Fintype α] [Fintype β] in
/-- The conditional law at a sample depends only on the partition of the observable. -/
lemma cond_congr_ker (p : Ω → ℝ) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') (ω : Ω) :
    cond p X (X ω) = cond p Y (Y ω) := by
  funext ω'
  have hm : mass p X (X ω) = mass p Y (Y ω) := by
    unfold mass; congr 1; ext ω''; simp [h ω'' ω]
  simp only [cond, hm, h ω' ω]

/-- Averaged conditioning depends only on the partition of the observable. -/
lemma avg_congr_ker (p : Ω → ℝ) {X : Ω → α} {Y : Ω → β} (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω')
    (f : (Ω → ℝ) → ℝ) : avg p X f = avg p Y f := by
  rw [avg_eq_sum, avg_eq_sum]
  exact sum_congr rfl fun ω _ => by rw [cond_congr_ker p h ω]

end Entropy
