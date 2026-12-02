/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Set

/-!
# Shannon entropy on a finite sample space: the chain rule and averaged conditioning

The classical information structures of Baudot–Bennequin (*The homological nature of entropy*,
Entropy 17 (2015)) and Vigneaux (*Information structures and their cohomology*, TAC 35 (2020)):
observables are functions `X : Ω → α` on a finite sample space `Ω`, and a law is a function `p : Ω →
ℝ` (non-negative, summing to `1` where it matters).

* `mass p X x = P(X = x)`.
* `H p X = ∑ₓ negMulLog P(X = x) = −∑ₓ P(X = x) log P(X = x)` (natural logarithm).
* `cond p X x` is the conditional law `P | X = x`. It is `0` when `P(X = x) = 0`, a value that never
  matters because it is always multiplied by `P(X = x)`.
* `avg p X f = ∑ₓ P(X = x) · f(P | X = x)` is Shannon's **averaged conditioning**: the action of the
  observable `X` on functions of the law (BB15 eq. (1); Vigneaux eq. (16) with `α = 1`).

Main results:
* `chain_rule`: `H(X,Y) = H(X) + X.H(Y)`, Shannon's equation. In cohomological terms it is the
  1-cocycle equation `0 = X.f[Y] − f[XY] + f[X]` (Vigneaux (17)) for `f = H`.
* `avg_avg`: `X.(Y.f) = (X,Y).f`, so averaged conditioning is an action of the monoid of observables
  (the associativity `(S′S).F = S′.(S.F)` of BB15).
* `H_nonneg`, `H_const`: entropy is non-negative and vanishes on a constant observable.

*Idea of the chain rule.* The joint mass factors as `P(X=x, Y=y) = P(X=x) · P(Y=y | X=x)`
(`mass_pair`). `negMulLog` turns this product into a sum (`Real.negMulLog_mul`), and the conditional
masses add up to `1` (`sum_mass_cond`).
-/

open Finset Real

namespace Entropy

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `P(X = x)`. -/
def mass (p : Ω → ℝ) (X : Ω → α) (x : α) : ℝ := ∑ ω with X ω = x, p ω

/-- Shannon entropy `H(X; P) = −∑ₓ P(X = x) log P(X = x)`. -/
noncomputable def H (p : Ω → ℝ) (X : Ω → α) : ℝ := ∑ x, negMulLog (mass p X x)

/-- The conditional law `P | X = x` (zero when `P(X = x) = 0`). -/
noncomputable def cond (p : Ω → ℝ) (X : Ω → α) (x : α) : Ω → ℝ :=
  fun ω => if X ω = x then p ω / mass p X x else 0

/-- Averaged conditioning `X.f (P) = ∑ₓ P(X = x) f(P | X = x)`. -/
noncomputable def avg (p : Ω → ℝ) (X : Ω → α) (f : (Ω → ℝ) → ℝ) : ℝ :=
  ∑ x, mass p X x * f (cond p X x)

/-- The joint observable `(X, Y)`. -/
def pair (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

/-- The masses of `X` add up to the total mass. -/
lemma sum_mass (p : Ω → ℝ) (X : Ω → α) : ∑ x, mass p X x = ∑ ω, p ω :=
  Finset.sum_fiberwise univ X p

omit [Fintype α] in
lemma mass_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (x : α) : 0 ≤ mass p X x :=
  sum_nonneg fun ω _ => hp ω

omit [Fintype α] in
/-- A null event carries no mass at any of its points. -/
lemma eq_zero_of_mass_eq_zero {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {X : Ω → α} {x : α}
    (h : mass p X x = 0) {ω : Ω} (hω : X ω = x) : p ω = 0 :=
  (sum_eq_zero_iff_of_nonneg fun ω _ => hp ω).1 h ω (by simp [hω])

omit [Fintype α] in
lemma mass_le_sum {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (x : α) :
    mass p X x ≤ ∑ ω, p ω :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hp ω

omit [Fintype α] [Fintype β] in
/-- **Factorization of the joint mass**: `P(X = x, Y = y) = P(X = x) · P(Y = y | X = x)`. -/
lemma mass_pair {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    mass p (pair X Y) (x, y) = mass p X x * mass (cond p X x) Y y := by
  set m := mass p X x with hm
  have hm' : ∑ ω with X ω = x, p ω = m := rfl
  simp only [mass, cond, hm']
  rw [sum_filter (p := fun ω => pair X Y ω = (x, y)), sum_filter (p := fun ω => Y ω = y), mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hx : X ω = x
  · by_cases hy : Y ω = y
    · simp only [pair, hx, hy, if_true]
      by_cases h0 : m = 0
      · have h' := eq_zero_of_mass_eq_zero hp (hm.symm.trans h0) hx
        simp [h', h0]
      · rw [mul_div_cancel₀ _ h0]
    · simp [pair, hy]
  · simp [pair, hx]

omit [Fintype α] in
/-- The conditional masses of `Y` add up to `1` when the conditioning event has positive mass. -/
lemma sum_mass_cond {p : Ω → ℝ} (X : Ω → α) (Y : Ω → β) {x : α} (hx : mass p X x ≠ 0) :
    ∑ y, mass (cond p X x) Y y = 1 := by
  rw [sum_mass]
  simp only [cond]
  rw [← sum_filter, ← sum_div]
  exact div_self hx

/-- **Shannon's chain rule** `H(X,Y) = H(X) + X.H(Y)`: the entropy is a 1-cocycle (Vigneaux (17)).
-/
theorem chain_rule {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    H p (pair X Y) = H p X + avg p X (fun q => H q Y) := by
  simp only [H, avg, Fintype.sum_prod_type, mass_pair hp, negMulLog_mul, sum_add_distrib, ← mul_sum,
    ← sum_mul]
  rw [add_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h0 : mass p X x = 0
  · simp [h0]
  · rw [sum_mass_cond X Y h0, one_mul, add_comm]

/-- On a constant observable the entropy vanishes (the law is normalized). -/
theorem H_const {p : Ω → ℝ} (h1 : ∑ ω, p ω = 1) (c : α) : H p (fun _ => c) = 0 := by
  unfold H
  rw [sum_eq_single c]
  · simp [mass, h1]
  · intro b _ hb
    simp [mass, Ne.symm hb]
  · simp

/-- Entropy is non-negative. -/
theorem H_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (X : Ω → α) : 0 ≤ H p X :=
  sum_nonneg fun x _ => negMulLog_nonneg (mass_nonneg hp X x) (h1 ▸ mass_le_sum hp X x)

omit [Fintype α] [Fintype β] in
/-- Conditioning twice is conditioning by the pair, on events of positive mass. -/
lemma cond_cond {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) {x : α} {y : β}
    (h : mass p (pair X Y) (x, y) ≠ 0) :
    cond (cond p X x) Y y = cond p (pair X Y) (x, y) := by
  rw [mass_pair hp] at h
  have hx : mass p X x ≠ 0 := left_ne_zero_of_mul h
  funext ω
  simp only [cond, pair, Prod.mk.injEq, mass_pair hp]
  by_cases hX : X ω = x <;> by_cases hY : Y ω = y <;> simp [hX, hY, div_div]

/-- **Averaged conditioning is an action**: `X.(Y.f) = (X,Y).f` (BB15: `(S′S).F = S′.(S.F)`). -/
theorem avg_avg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (f : (Ω → ℝ) → ℝ) :
    avg p X (fun q => avg q Y f) = avg p (pair X Y) f := by
  simp only [avg, Fintype.sum_prod_type, mul_sum, ← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← mass_pair hp]
  by_cases h : mass p (pair X Y) (x, y) = 0
  · simp [h]
  · rw [cond_cond hp X Y h]

end Entropy
