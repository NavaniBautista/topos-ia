/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Linear Logic: soundness and an explicit approximation rate

Flinkow, Atkey, Capucci, Komendantskaya et al., *Quantitative Linear Logic for Neuro-Symbolic
Learning and Verification* (arXiv:2605.13845v2). Truth values are extended reals with the **reverse
order**: lower is truer, like a loss (§3). The non-linear connectives of their eq. (1) are, for
hardness `p > 0`,

  `a ∩ᵖ b = (1/p) log (e^{pa} + e^{pb})`  (conjunction, a smoothed **max**: log-sum-exp),
  `a ∪ᵖ b = −(1/p) log (e^{−pa} + e^{−pb})`  (disjunction, a smoothed **min**),

and negation is `−` (Def 3.5). The Boolean semantics (Def 3.6) reads an atom `y` as true iff `y ≤
0`. We work with finite (real) truth values, on the fragment `¬, ∧, ∨` of their Def 3.3.

* `max_le_capP`, `capP_le_max_add`: `max a b ≤ a ∩ᵖ b ≤ max a b + log 2 / p`; dually for `∪ᵖ` and
  `min`.
* `soundness` (**Flinkow Thm 3.7**, on this fragment): `⟦φ⟧_B ↔ ⟦φ⟧_∞ ≤ 0`, where `⟦·⟧_∞` uses
  `max/min`.
* `approx` (**new, with explicit rate**): `|⟦φ⟧_p − ⟦φ⟧_∞| ≤ c(φ) · log 2 / p`, where `c(φ)` is the
  number of binary connectives. Hence `⟦φ⟧_p → ⟦φ⟧_∞` as `p → ∞` (`tendsto`), and a strictly true
  formula (`⟦φ⟧_∞ < 0`) is strictly true at every hardness `p > c(φ) log 2 / |⟦φ⟧_∞|`
  (`eventually_true`).

The paper states the limit (its Table 1 and §3, and Capucci et al. Thm 4.8 for provability). The
rate is our addition. Its proof: `∩ᵖ` is within `log 2 / p` of `max`, and `max` is 1-Lipschitz for
the sup norm (`abs_max_sub_max_le_max`), so the errors add up along the formula.
-/

open Real

namespace QLL

/-- Conjunction `a ∩ᵖ b = (1/p) log (e^{pa} + e^{pb})`: a smoothed maximum. -/
noncomputable def capP (p a b : ℝ) : ℝ := log (exp (p * a) + exp (p * b)) / p

/-- Disjunction `a ∪ᵖ b = −(1/p) log (e^{−pa} + e^{−pb})`: a smoothed minimum. -/
noncomputable def cupP (p a b : ℝ) : ℝ := -(log (exp (-p * a) + exp (-p * b)) / p)

lemma cupP_eq (p a b : ℝ) : cupP p a b = -capP p (-a) (-b) := by
  simp [cupP, capP, mul_neg, neg_mul]

lemma max_le_capP {p : ℝ} (hp : 0 < p) (a b : ℝ) : max a b ≤ capP p a b := by
  unfold capP
  rw [le_div_iff₀ hp, mul_comm]
  have hS : exp (p * max a b) ≤ exp (p * a) + exp (p * b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [exp_pos (p * a)]
    · rw [max_eq_left h]; linarith [exp_pos (p * b)]
  calc p * max a b = log (exp (p * max a b)) := (log_exp _).symm
    _ ≤ _ := log_le_log (exp_pos _) hS

lemma capP_le_max_add {p : ℝ} (hp : 0 < p) (a b : ℝ) : capP p a b ≤ max a b + log 2 / p := by
  unfold capP
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  have ha : exp (p * a) ≤ exp (p * max a b) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left a b) hp.le)
  have hb : exp (p * b) ≤ exp (p * max a b) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right a b) hp.le)
  calc log (exp (p * a) + exp (p * b)) ≤ log (2 * exp (p * max a b)) :=
        log_le_log (by positivity) (by linarith)
    _ = max a b * p + log 2 := by
        rw [log_mul two_ne_zero (exp_pos _).ne', log_exp]; ring

lemma abs_capP_sub_max {p : ℝ} (hp : 0 < p) (a b : ℝ) : |capP p a b - max a b| ≤ log 2 / p := by
  rw [abs_le]; constructor <;> linarith [max_le_capP hp a b, capP_le_max_add hp a b,
    div_nonneg (log_nonneg one_le_two) hp.le]

lemma abs_cupP_sub_min {p : ℝ} (hp : 0 < p) (a b : ℝ) : |cupP p a b - min a b| ≤ log 2 / p := by
  rw [cupP_eq, show min a b = -max (-a) (-b) by simp [max_neg_neg], ← abs_neg]
  convert abs_capP_sub_max hp (-a) (-b) using 2; ring

/-! ## Formulas and their three semantics -/

/-- Formulas over `n` atoms (the fragment `¬, ∧, ∨` of Flinkow Def 3.3). -/
inductive Formula (n : ℕ) where
  | atom : Fin n → Formula n
  | neg : Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n

variable {n : ℕ}

/-- Number of binary connectives. -/
def Formula.size : Formula n → ℕ
  | .atom _ => 0
  | .neg φ => φ.size
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- The additive semantics at hardness `p` (Def 3.5): lower is truer. -/
noncomputable def semP (p : ℝ) (y : Fin n → ℝ) : Formula n → ℝ
  | .atom i => y i
  | .neg φ => -semP p y φ
  | .and φ ψ => capP p (semP p y φ) (semP p y ψ)
  | .or φ ψ => cupP p (semP p y φ) (semP p y ψ)

/-- The limit semantics `p = ∞`: `∧ = max`, `∨ = min`. -/
def semInf (y : Fin n → ℝ) : Formula n → ℝ
  | .atom i => y i
  | .neg φ => -semInf y φ
  | .and φ ψ => max (semInf y φ) (semInf y ψ)
  | .or φ ψ => min (semInf y φ) (semInf y ψ)

/-- The Boolean semantics (Def 3.6): an atom is true iff its value is `≤ 0`; `¬φ` is true iff
`⟦φ⟧_∞ ≥ 0`. -/
def semB (y : Fin n → ℝ) : Formula n → Prop
  | .atom i => y i ≤ 0
  | .neg φ => 0 ≤ semInf y φ
  | .and φ ψ => semB y φ ∧ semB y ψ
  | .or φ ψ => semB y φ ∨ semB y ψ

/-- **Soundness (Flinkow Thm 3.7)**: `⟦φ⟧_B ↔ ⟦φ⟧_∞ ≤ 0`. -/
theorem soundness (y : Fin n → ℝ) (φ : Formula n) : semB y φ ↔ semInf y φ ≤ 0 := by
  induction φ with
  | atom i => rfl
  | neg φ _ => simp [semB, semInf]
  | and φ ψ hφ hψ => simp [semB, semInf, hφ, hψ]
  | or φ ψ hφ hψ => simp [semB, semInf, hφ, hψ]

/-- **Explicit approximation rate**: `|⟦φ⟧_p − ⟦φ⟧_∞| ≤ c(φ) · log 2 / p`. -/
theorem approx {p : ℝ} (hp : 0 < p) (y : Fin n → ℝ) (φ : Formula n) :
    |semP p y φ - semInf y φ| ≤ φ.size * (log 2 / p) := by
  have hl : 0 ≤ log 2 / p := div_nonneg (log_nonneg one_le_two) hp.le
  induction φ with
  | atom i => simp [semP, semInf, Formula.size]
  | neg φ ih =>
    simp only [semP, semInf, Formula.size]
    rw [show -semP p y φ - -semInf y φ = -(semP p y φ - semInf y φ) by ring, abs_neg]; exact ih
  | and φ ψ ihφ ihψ =>
    simp only [semP, semInf, Formula.size]
    have h1 := abs_capP_sub_max hp (semP p y φ) (semP p y ψ)
    have h2 := abs_max_sub_max_le_max (semP p y φ) (semP p y ψ) (semInf y φ) (semInf y ψ)
    have h3 : max |semP p y φ - semInf y φ| |semP p y ψ - semInf y ψ|
        ≤ (φ.size + ψ.size : ℕ) * (log 2 / p) := by
      push_cast; apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) φ.size,
          Nat.cast_nonneg (α := ℝ) ψ.size]
    calc |capP p (semP p y φ) (semP p y ψ) - max (semInf y φ) (semInf y ψ)|
        ≤ |capP p (semP p y φ) (semP p y ψ) - max (semP p y φ) (semP p y ψ)|
          + |max (semP p y φ) (semP p y ψ) - max (semInf y φ) (semInf y ψ)| := abs_sub_le _ _ _
      _ ≤ ((φ.size + ψ.size + 1 : ℕ) : ℝ) * (log 2 / p) := by push_cast at h3 ⊢; linarith
  | or φ ψ ihφ ihψ =>
    simp only [semP, semInf, Formula.size]
    have h1 := abs_cupP_sub_min hp (semP p y φ) (semP p y ψ)
    have h2 := abs_min_sub_min_le_max (semP p y φ) (semP p y ψ) (semInf y φ) (semInf y ψ)
    have h3 : max |semP p y φ - semInf y φ| |semP p y ψ - semInf y ψ|
        ≤ (φ.size + ψ.size : ℕ) * (log 2 / p) := by
      push_cast; apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) φ.size,
          Nat.cast_nonneg (α := ℝ) ψ.size]
    calc |cupP p (semP p y φ) (semP p y ψ) - min (semInf y φ) (semInf y ψ)|
        ≤ |cupP p (semP p y φ) (semP p y ψ) - min (semP p y φ) (semP p y ψ)|
          + |min (semP p y φ) (semP p y ψ) - min (semInf y φ) (semInf y ψ)| := abs_sub_le _ _ _
      _ ≤ ((φ.size + ψ.size + 1 : ℕ) : ℝ) * (log 2 / p) := by push_cast at h3 ⊢; linarith

/-- The `p`-semantics converges to the limit semantics as the hardness grows. -/
theorem tendsto (y : Fin n → ℝ) (φ : Formula n) :
    Filter.Tendsto (fun p => semP p y φ) Filter.atTop (nhds (semInf y φ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (φ.size * log 2 / ε)
  refine ⟨max 1 N, fun p hp => ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hp)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (approx hp0 y φ) ?_
  have hNp : (N : ℝ) ≤ p := le_trans (le_max_right _ _) hp
  rw [mul_div_assoc', div_lt_iff₀ hp0]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-- A strictly true formula (`⟦φ⟧_∞ < 0`) is strictly true at every hardness beyond the explicit
threshold `c(φ) log 2 / |⟦φ⟧_∞|`. -/
theorem eventually_true (y : Fin n → ℝ) (φ : Formula n) {p : ℝ} (hp : 0 < p)
    (hbig : φ.size * log 2 < p * -semInf y φ) : semP p y φ < 0 := by
  have := (abs_le.1 (approx hp y φ)).2
  have e : φ.size * (log 2 / p) < -semInf y φ := by
    rw [mul_div_assoc', div_lt_iff₀ hp]; linarith
  linarith

end QLL
