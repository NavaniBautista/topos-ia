/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib.Algebra.BigOperators.Fin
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
0`, and `¬φ` as true iff `⟦φ⟧_∞ ≥ 0`: at `0` a formula and its negation are both true (the paper's
convention). We work with finite (real) truth values, on the fragment `¬, ∧, ∨` of their Def 3.3.

* `max_le_capP`, `capP_le_max_add`: `max a b ≤ a ∩ᵖ b ≤ max a b + log 2 / p`; dually for `∪ᵖ` and
  `min`.
* `soundness` (**Flinkow Thm 3.7**, on this fragment): `⟦φ⟧_B ↔ ⟦φ⟧_∞ ≤ 0`, where `⟦·⟧_∞` uses
  `max/min`.
* `semP_andAll` (associativity of `∩ᵖ`): the conjunction of all `k` atoms, each once (`andAll`), is
  the flat log-sum-exp `(1/p) log Σ_j e^{p y_j}`; it lies within `log k / p` of the max of the atoms
  (`le_semP_andAll`, `semP_andAll_le`, `abs_semP_andAll_sub_le`).
* `approx`: `|⟦φ⟧_p − ⟦φ⟧_∞| ≤ c(φ) · log 2 / p`, where `c(φ)` is the
  number of binary connectives. Hence `⟦φ⟧_p → ⟦φ⟧_∞` as `p → ∞` (`tendsto`), and a strictly true
  formula (`⟦φ⟧_∞ < 0`) is strictly true at every hardness `p > c(φ) log 2 / |⟦φ⟧_∞|`
  (`eventually_true`).

The paper states the limit (its Table 1 and §3, and Capucci et al. Thm 4.8 for provability). The
rate is not new: it follows from the textbook bound `max ≤ LSE ≤ max + log n / p` for the
log-sum-exp of `n` terms, because `∩ᵖ` is within `log 2 / p` of `max` and `max` is 1-Lipschitz for
the sup norm (`abs_max_sub_max_le_max`), so the errors add up along the formula. Nor is it sharp:
`∩ᵖ` is associative, so a conjunction of `k` atoms is the log-sum-exp of the `k` atoms, within
`log k / p` of their max (`abs_semP_andAll_sub_le`), while `approx` gives `(k − 1) log 2 / p`.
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

/-- One binary step of `approx`: the smoothing error `l` plus the error propagated by a connective
that is 1-Lipschitz for the sup norm. -/
lemma approx_step {S M : ℝ → ℝ → ℝ} {k₁ k₂ : ℕ} {l x y x' y' : ℝ} (hl : 0 ≤ l)
    (hx : |x - x'| ≤ k₁ * l) (hy : |y - y'| ≤ k₂ * l) (hS : |S x y - M x y| ≤ l)
    (hM : |M x y - M x' y'| ≤ max |x - x'| |y - y'|) :
    |S x y - M x' y'| ≤ ((k₁ + k₂ + 1 : ℕ) : ℝ) * l := by
  have hk : max |x - x'| |y - y'| ≤ (k₁ + k₂ : ℝ) * l :=
    max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) k₂]) (by nlinarith [Nat.cast_nonneg (α := ℝ) k₁])
  calc |S x y - M x' y'| ≤ |S x y - M x y| + |M x y - M x' y'| := abs_sub_le _ _ _
    _ ≤ _ := by push_cast; linarith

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
    exact approx_step hl ihφ ihψ (abs_capP_sub_max hp _ _) (abs_max_sub_max_le_max _ _ _ _)
  | or φ ψ ihφ ihψ =>
    exact approx_step hl ihφ ihψ (abs_cupP_sub_min hp _ _) (abs_min_sub_min_le_max _ _ _ _)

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

/-! ## The conjunction of all atoms: a flat log-sum-exp -/

variable {k : ℕ}

/-- The conjunction of the atoms of a list (with a first atom), nested to the right. -/
def andList : Fin k → List (Fin k) → Formula k
  | i, [] => .atom i
  | i, j :: l => .and (.atom i) (andList j l)

theorem semB_andList (y : Fin k → ℝ) (i : Fin k) (l : List (Fin k)) :
    semB y (andList i l) ↔ ∀ j ∈ i :: l, y j ≤ 0 := by
  induction l generalizing i with
  | nil => simp [andList, semB]
  | cons j l ih => simp [andList, semB, ih]

theorem size_andList (i : Fin k) (l : List (Fin k)) : (andList i l).size = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => simp [andList, Formula.size, ih]

/-- Every atom of the list lies below the sharp value of the conjunction. -/
theorem le_semInf_andList (y : Fin k → ℝ) (i : Fin k) (l : List (Fin k)) :
    ∀ j ∈ i :: l, y j ≤ semInf y (andList i l) := by
  induction l generalizing i with
  | nil => simp [andList, semInf]
  | cons j l ih =>
    intro m hm
    simp only [andList, semInf]
    rcases List.mem_cons.1 hm with rfl | hm
    · exact le_max_left _ _
    · exact (ih j m hm).trans (le_max_right _ _)

/-- The sharp value of the conjunction is one of its atoms (the max is attained). -/
theorem exists_semInf_andList_eq (y : Fin k → ℝ) (i : Fin k) (l : List (Fin k)) :
    ∃ j ∈ i :: l, semInf y (andList i l) = y j := by
  induction l generalizing i with
  | nil => exact ⟨i, List.mem_singleton_self i, rfl⟩
  | cons j l ih =>
    obtain ⟨m, hm, e⟩ := ih j
    simp only [andList, semInf]
    rcases le_total (y i) (semInf y (andList j l)) with h | h
    · exact ⟨m, List.mem_cons_of_mem _ hm, (max_eq_right h).trans e⟩
    · exact ⟨i, List.mem_cons_self, max_eq_left h⟩

/-- **Associativity of `∩ᵖ`**: `e^{p ⟦i ∧ (j ∧ ⋯)⟧_p} = e^{p y_i} + e^{p y_j} + ⋯`, so a
right-nested conjunction of atoms is the log-sum-exp of its atoms. -/
theorem exp_mul_semP_andList {p : ℝ} (hp : p ≠ 0) (y : Fin k → ℝ) (i : Fin k)
    (l : List (Fin k)) :
    exp (p * semP p y (andList i l)) = ((i :: l).map fun j => exp (p * y j)).sum := by
  induction l generalizing i with
  | nil => simp [andList, semP]
  | cons j l ih =>
    simp only [andList, semP, capP]
    rw [mul_div_cancel₀ _ hp, exp_log (by positivity), ih]
    simp

/-- **The conjunction of all `k ≥ 1` atoms**, each exactly once: `y₀ ∧ (y₁ ∧ (⋯ ∧ y_{k−1}))`. -/
def andAll {k : ℕ} [h : NeZero k] : Formula k :=
  match k, h with
  | 0, h => absurd rfl h.ne
  | m + 1, _ => andList 0 ((List.finRange m).map Fin.succ)

theorem andAll_succ (m : ℕ) [NeZero (m + 1)] :
    (andAll : Formula (m + 1)) = andList 0 ((List.finRange m).map Fin.succ) := rfl

lemma mem_atomList {m : ℕ} (j : Fin (m + 1)) :
    j ∈ (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ := by
  rw [← List.finRange_succ]; exact List.mem_finRange j

lemma sum_atomList {m : ℕ} (g : Fin (m + 1) → ℝ) :
    (((0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ).map g).sum = ∑ j, g j := by
  rw [← List.finRange_succ, Fin.sum_univ_def]

lemma exists_eq_succ [NeZero k] : ∃ m, k = m + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩

theorem semB_andAll [NeZero k] (y : Fin k → ℝ) : semB y andAll ↔ ∀ j, y j ≤ 0 := by
  obtain ⟨m, rfl⟩ := exists_eq_succ (k := k)
  rw [andAll_succ, semB_andList]
  exact ⟨fun h j => h j (mem_atomList j), fun h j _ => h j⟩

/-- `k − 1` binary connectives: `approx` bounds the error by `(k − 1) log 2 / p`. -/
theorem size_andAll [NeZero k] : (andAll : Formula k).size = k - 1 := by
  obtain ⟨m, rfl⟩ := exists_eq_succ (k := k)
  rw [andAll_succ, size_andList, List.length_map, List.length_finRange]; rfl

theorem le_semInf_andAll [NeZero k] (y : Fin k → ℝ) (j : Fin k) : y j ≤ semInf y andAll := by
  obtain ⟨m, rfl⟩ := exists_eq_succ (k := k)
  rw [andAll_succ]; exact le_semInf_andList y _ _ j (mem_atomList j)

/-- The sharp value of the conjunction of all atoms is their max, attained at some atom. -/
theorem exists_semInf_andAll_eq [NeZero k] (y : Fin k → ℝ) : ∃ j, semInf y andAll = y j := by
  obtain ⟨m, rfl⟩ := exists_eq_succ (k := k)
  obtain ⟨j, -, e⟩ := exists_semInf_andList_eq y 0 ((List.finRange m).map Fin.succ)
  exact ⟨j, by rw [andAll_succ, e]⟩

/-- **The conjunction of all atoms is a flat log-sum-exp**:
`⟦⋀_j y_j⟧_p = (1/p) log Σ_j e^{p y_j}`. -/
theorem semP_andAll {p : ℝ} (hp : p ≠ 0) [NeZero k] (y : Fin k → ℝ) :
    semP p y andAll = log (∑ j, exp (p * y j)) / p := by
  obtain ⟨m, rfl⟩ := exists_eq_succ (k := k)
  have h := exp_mul_semP_andList hp y 0 ((List.finRange m).map Fin.succ)
  rw [sum_atomList] at h
  rw [andAll_succ, eq_div_iff hp, ← h, log_exp, mul_comm]

/-- Every atom lies below the smooth value of the conjunction of all atoms. -/
theorem le_semP_andAll {p : ℝ} (hp : 0 < p) [NeZero k] (y : Fin k → ℝ) (j : Fin k) :
    y j ≤ semP p y andAll := by
  rw [semP_andAll hp.ne', le_div_iff₀ hp, mul_comm]
  calc p * y j = log (exp (p * y j)) := (log_exp _).symm
    _ ≤ log (∑ i, exp (p * y i)) :=
      log_le_log (exp_pos _)
        (Finset.single_le_sum (fun i _ => (exp_pos (p * y i)).le) (Finset.mem_univ j))

/-- … and exceeds any common upper bound `M` of the atoms by at most `log k / p`. -/
theorem semP_andAll_le {p : ℝ} (hp : 0 < p) [NeZero k] (y : Fin k → ℝ) {M : ℝ}
    (hM : ∀ j, y j ≤ M) : semP p y andAll ≤ M + log k / p := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [semP_andAll hp.ne', div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  calc log (∑ j, exp (p * y j)) ≤ log (k * exp (p * M)) := by
        refine log_le_log (Finset.sum_pos (fun _ _ => exp_pos _) ⟨0, Finset.mem_univ _⟩) ?_
        calc ∑ j, exp (p * y j) ≤ ∑ _j : Fin k, exp (p * M) :=
              Finset.sum_le_sum fun j _ => exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM j) hp.le)
          _ = k * exp (p * M) := by simp
    _ = M * p + log k := by rw [log_mul hk.ne' (exp_pos _).ne', log_exp]; ring

/-- **The flat rate**: `|⟦⋀_j y_j⟧_p − ⟦⋀_j y_j⟧_∞| ≤ log k / p`, sharper than the
`(k − 1) log 2 / p` of `approx` for the same formula. -/
theorem abs_semP_andAll_sub_le {p : ℝ} (hp : 0 < p) [NeZero k] (y : Fin k → ℝ) :
    |semP p y andAll - semInf y andAll| ≤ log k / p := by
  obtain ⟨j, hj⟩ := exists_semInf_andAll_eq y
  have h1 := le_semP_andAll hp y j
  have h2 := semP_andAll_le hp y (le_semInf_andAll y)
  have h0 : 0 ≤ log k / p := div_nonneg (log_natCast_nonneg k) hp.le
  rw [abs_le]; constructor <;> linarith

end QLL
