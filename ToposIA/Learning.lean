/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Logic
import ToposIA.QLL
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

/-!
# Learning: "the layer decides `P`" as a loss

The logic of a point `y` of the site (`ToposIA.Logic`) becomes a differentiable objective through
quantitative linear logic (Flinkow et al., `ToposIA.QLL`; lower is truer). For every state `c` of
`y`, its **mixing count** is `m_c = #(P ∩ c) · #(¬P ∩ c)` and its **atom** is `m_c − 1/2`. Counts
are integers, so the atom is `−1/2` (true) when `c` is pure and at least `1/2` (false) when `c` is
mixed. It is never `0`, the boundary where QLL's Boolean semantics makes a formula and its negation
both true. The formula `φ_y = ⋀_c (m_c − 1/2)` (`decidedFormula`, each atom once) says "no state
mixes `P` and `¬P`".

Main results. Here `k` is the number of states of `y`, and the dataset is nonempty.

* `decided_iff_semB`, `not_decided_iff_semB_neg`: `y` decides `P` iff `φ_y` is true in the Boolean
  semantics of QLL, and does not decide it iff `¬φ_y` is true. The encoding has no degenerate
  boundary.
* `decidedLoss_eq`: the smooth value of `φ_y` at hardness `p`, the **loss**, is the flat log-sum-exp
  `(1/p) log Σ_c e^{p (m_c − 1/2)}` (`∩ᵖ` is associative, `QLL.semP_andAll`).
* **`decidedLoss_neg_iff` (sign theorem)**: for `p > 2 log k`, the loss is negative iff `y` decides
  `P`; since `k ≤ |Ω|`, the single hardness `2 log |Ω|` works at every point
  (`decidedLoss_neg_iff_of_card`). Quantitatively, the loss is `log k / p − 1/2` when `y` decides
  `P` (`decidedLoss_of_decided`) and at least `1/2` when it does not (`half_le_decidedLoss`).
* `decided_loss_approx`: the loss is within `log k / p` of its sharp value `max_c (m_c − 1/2)`.

**Trainability.** The counts above do not vary with the weights. A trainable version uses **soft
states**: a soft assignment `k(θ) : Ω → Fin K → ℝ` of samples to `K` states, depending on parameters
`θ` (e.g. a softmax over cluster scores computed from the activities).

* `semP_contDiff`: the smooth QLL semantics is `C^n` in the atoms, for every `n`.
* `softAtoms`: soft atoms `(Σ_{ω∈P} k ω c)(Σ_{ω∉P} k ω c) − 1/2`.
* `softAtoms_hard`: on the hard assignment of the states of `y`, they are exactly the atoms of `y`.
* `loss_contDiff`: **the loss `θ ↦ ⟦φ⟧_p (softAtoms (k θ))` is `C^n` in `θ` whenever `k` is.**

Not proved here: that training decreases the loss, or that the soft assignment tends to the hard
one as the scores sharpen.
-/

open Finset

namespace QLL

/-- The smooth semantics is smooth in the atoms. -/
theorem semP_contDiff {n : ℕ} {m : WithTop ℕ∞} (p : ℝ) (φ : Formula n) :
    ContDiff ℝ m fun y : Fin n → ℝ => semP p y φ := by
  induction φ with
  | atom i => exact contDiff_apply ℝ ℝ i
  | neg φ ih => exact ih.neg
  | and φ ψ hφ hψ =>
    simp only [semP, capP]
    refine ContDiff.div_const
      (ContDiff.log ?_ fun y => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne') _
    exact ((contDiff_const.mul hφ).exp).add ((contDiff_const.mul hψ).exp)
  | or φ ψ hφ hψ =>
    simp only [semP, cupP]
    refine (ContDiff.div_const
      (ContDiff.log ?_ fun y => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne') _).neg
    exact ((contDiff_const.mul hφ).exp).add ((contDiff_const.mul hψ).exp)

end QLL

namespace Γ

variable {G : Γ} {Ω : Type*} [Fintype Ω] (N : Net G Ω)

/-- The states of `y`, as a finite type. -/
abbrev St (y : X G) := Quotient (states N y)

open scoped Classical in
/-- The number `k` of states of `y`. -/
noncomputable abbrev numStates (y : X G) : ℕ := Fintype.card (St N y)

open scoped Classical in
/-- The states of `y`, numbered `0, …, k − 1`. -/
noncomputable def stateEquiv (y : X G) : St N y ≃ Fin (numStates N y) := Fintype.equivFin _

/-- On a nonempty dataset every point has at least one state. -/
instance [Nonempty Ω] (y : X G) : NeZero (numStates N y) :=
  ⟨fun h => (h ▸ stateEquiv N y ⟦Classical.arbitrary Ω⟧ : Fin 0).elim0⟩

open scoped Classical in
/-- The mixing count of a state: number of samples of `P` in it times number of samples of `¬P` in
it. -/
noncomputable def mixing (y : X G) (P : Set Ω) (c : St N y) : ℝ :=
  ((univ.filter fun ω => (⟦ω⟧ : St N y) = c ∧ ω ∈ P).card *
    (univ.filter fun ω => (⟦ω⟧ : St N y) = c ∧ ω ∉ P).card : ℕ)

open scoped Classical in
lemma mixing_nonpos_iff (y : X G) (P : Set Ω) (c : St N y) :
    mixing N y P c ≤ 0 ↔
      ¬ ∃ ω ω', (⟦ω⟧ : St N y) = c ∧ ω ∈ P ∧ (⟦ω'⟧ : St N y) = c ∧ ω' ∉ P := by
  rw [mixing, Nat.cast_nonpos, Nat.mul_eq_zero, Finset.card_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff]
  constructor
  · rintro (h | h) ⟨ω, ω', hc, hP, hc', hP'⟩
    · exact h (mem_univ ω) ⟨hc, hP⟩
    · exact h (mem_univ ω') ⟨hc', hP'⟩
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨⟨ω, -, hω⟩, ⟨ω', -, hω'⟩⟩ := hn
    exact h ⟨ω, ω', hω.1, hω.2, hω'.1, hω'.2⟩

theorem decided_iff_mixing (y : X G) (P : Set Ω) :
    Decided N y P ↔ ∀ c, mixing N y P c ≤ 0 := by
  rw [decided_iff_separates]
  simp_rw [mixing_nonpos_iff]
  constructor
  · rintro h c ⟨ω, ω', hc, hP, hc', hP'⟩
    exact h ω ω' hP hP' (Quotient.exact (hc.trans hc'.symm))
  · intro h ω ω' hP hP' e
    exact h ⟦ω⟧ ⟨ω, ω', rfl, hP, (Quotient.sound e).symm, hP'⟩

/-- A mixing count is a natural number: `0` or at least `1`. -/
lemma mixing_eq_zero_or_one_le (y : X G) (P : Set Ω) (c : St N y) :
    mixing N y P c = 0 ∨ 1 ≤ mixing N y P c := by
  have key : ∀ n : ℕ, (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := fun n => by
    rcases n.eq_zero_or_pos with h | h
    · exact .inl (by simp [h])
    · exact .inr (by exact_mod_cast h)
  unfold mixing
  exact key _

/-- **The QLL atoms of `y`**: the mixing count of each state minus `1/2`. -/
noncomputable def atoms (y : X G) (P : Set Ω) : Fin (numStates N y) → ℝ :=
  fun i => mixing N y P ((stateEquiv N y).symm i) - 1 / 2

/-- An atom is `−1/2` (pure state) or at least `1/2` (mixed state). -/
lemma atoms_eq_or_le (y : X G) (P : Set Ω) (i : Fin (numStates N y)) :
    atoms N y P i = -1 / 2 ∨ 1 / 2 ≤ atoms N y P i := by
  unfold atoms
  rcases mixing_eq_zero_or_one_le N y P ((stateEquiv N y).symm i) with h | h
  · left; rw [h]; norm_num
  · right; linarith

/-- An atom is never `0`. -/
lemma atoms_ne_zero (y : X G) (P : Set Ω) (i : Fin (numStates N y)) :
    atoms N y P i ≠ 0 := by
  rcases atoms_eq_or_le N y P i with h | h
  · rw [h]; norm_num
  · exact (lt_of_lt_of_le (by norm_num) h).ne'

lemma atoms_nonpos_iff (y : X G) (P : Set Ω) (i : Fin (numStates N y)) :
    atoms N y P i ≤ 0 ↔ mixing N y P ((stateEquiv N y).symm i) ≤ 0 := by
  unfold atoms
  rcases mixing_eq_zero_or_one_le N y P ((stateEquiv N y).symm i) with h | h
  · rw [h]; norm_num
  · constructor <;> intro <;> linarith

/-- **The formula `φ_y = ⋀_c (m_c − 1/2)`**: the conjunction of all the atoms of `y`, each once
(`QLL.andAll`). -/
noncomputable def decidedFormula [Nonempty Ω] (y : X G) : QLL.Formula (numStates N y) :=
  QLL.andAll

/-- **`y` decides `P` iff `φ_y` is true in the Boolean semantics of QLL.** -/
theorem decided_iff_semB [Nonempty Ω] (y : X G) (P : Set Ω) :
    Decided N y P ↔ QLL.semB (atoms N y P) (decidedFormula N y) := by
  rw [decidedFormula, QLL.semB_andAll, decided_iff_mixing]
  simp_rw [atoms_nonpos_iff]
  exact ⟨fun h j => h _, fun h c => by simpa using h (stateEquiv N y c)⟩

/-- … iff its sharp value is `≤ 0` (Flinkow Thm 3.7). -/
theorem decided_iff_semInf [Nonempty Ω] (y : X G) (P : Set Ω) :
    Decided N y P ↔ QLL.semInf (atoms N y P) (decidedFormula N y) ≤ 0 := by
  rw [decided_iff_semB, QLL.soundness]

/-- **No degenerate boundary**: `y` does not decide `P` iff `¬φ_y` is true in the Boolean semantics.
The sharp value of `φ_y` is one of the atoms, never `0`, so exactly one of `φ_y`, `¬φ_y` is true.
(With unshifted atoms, the mixing counts themselves, `¬φ_y` was always true.) -/
theorem not_decided_iff_semB_neg [Nonempty Ω] (y : X G) (P : Set Ω) :
    ¬ Decided N y P ↔ QLL.semB (atoms N y P) (.neg (decidedFormula N y)) := by
  have hne : QLL.semInf (atoms N y P) (decidedFormula N y) ≠ 0 := by
    obtain ⟨j, hj⟩ := QLL.exists_semInf_andAll_eq (atoms N y P)
    rw [decidedFormula, hj]
    exact atoms_ne_zero N y P j
  rw [decided_iff_semInf, not_le]
  change _ ↔ 0 ≤ _
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩

/-- **The loss "`y` decides `P`"** at hardness `p`: the smooth QLL value of `φ_y`. -/
noncomputable def decidedLoss [Nonempty Ω] (p : ℝ) (y : X G) (P : Set Ω) : ℝ :=
  QLL.semP p (atoms N y P) (decidedFormula N y)

open scoped Classical in
/-- **The loss is a flat log-sum-exp**: `(1/p) log Σ_c e^{p (m_c − 1/2)}`. -/
theorem decidedLoss_eq [Nonempty Ω] {p : ℝ} (hp : p ≠ 0) (y : X G) (P : Set Ω) :
    decidedLoss N p y P =
      Real.log (∑ c : St N y, Real.exp (p * (mixing N y P c - 1 / 2))) / p := by
  rw [decidedLoss, decidedFormula, QLL.semP_andAll hp]
  congr 2
  exact (stateEquiv N y).symm.sum_comp fun c => Real.exp (p * (mixing N y P c - 1 / 2))

/-- When `y` decides `P`, the loss is `log k / p − 1/2`. -/
theorem decidedLoss_of_decided [Nonempty Ω] {p : ℝ} (hp : p ≠ 0) {y : X G} {P : Set Ω}
    (h : Decided N y P) :
    decidedLoss N p y P = Real.log (numStates N y) / p - 1 / 2 := by
  have ha : ∀ i, atoms N y P i = -1 / 2 := fun i =>
    (atoms_eq_or_le N y P i).resolve_right fun hi => by
      have := (atoms_nonpos_iff N y P i).2 ((decided_iff_mixing N y P).1 h _)
      linarith
  have hk : (numStates N y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  rw [decidedLoss, decidedFormula, QLL.semP_andAll hp]
  simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_mul hk (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- When `y` does not decide `P`, the loss is at least `1/2`, at every hardness. -/
theorem half_le_decidedLoss [Nonempty Ω] {p : ℝ} (hp : 0 < p) {y : X G} {P : Set Ω}
    (h : ¬ Decided N y P) : 1 / 2 ≤ decidedLoss N p y P := by
  rw [decided_iff_mixing] at h
  push Not at h
  obtain ⟨c, hc⟩ := h
  have hi : 1 / 2 ≤ atoms N y P (stateEquiv N y c) := by
    refine (atoms_eq_or_le N y P _).resolve_left fun e => ?_
    have := (atoms_nonpos_iff N y P _).1 (by rw [e]; norm_num)
    simp only [Equiv.symm_apply_apply] at this
    linarith
  exact hi.trans (QLL.le_semP_andAll hp _ _)

/-- **Sign theorem.** Beyond the hardness `2 log k` (`k` the number of states of `y`), the loss is
negative exactly when `y` decides `P`. -/
theorem decidedLoss_neg_iff [Nonempty Ω] {p : ℝ} {y : X G}
    (hk : 2 * Real.log (numStates N y) < p) (P : Set Ω) :
    decidedLoss N p y P < 0 ↔ Decided N y P := by
  have hlog : 0 ≤ Real.log (numStates N y) := Real.log_natCast_nonneg _
  have hp : 0 < p := by linarith
  refine ⟨fun hl => ?_, fun hd => ?_⟩
  · by_contra hd
    linarith [half_le_decidedLoss N hp hd]
  · rw [decidedLoss_of_decided N hp.ne' hd, sub_neg, div_lt_iff₀ hp]
    linarith

open scoped Classical in
/-- There are at most `|Ω|` states. -/
theorem numStates_le_card (y : X G) : numStates N y ≤ Fintype.card Ω :=
  Fintype.card_quotient_le _

/-- **The sign theorem, uniformly**: beyond the hardness `2 log |Ω|`, at every point `y`, the loss
is negative exactly when `y` decides `P`. -/
theorem decidedLoss_neg_iff_of_card [Nonempty Ω] {p : ℝ} (hp : 2 * Real.log (Fintype.card Ω) < p)
    (y : X G) (P : Set Ω) : decidedLoss N p y P < 0 ↔ Decided N y P := by
  refine decidedLoss_neg_iff N (lt_of_le_of_lt ?_ hp) P
  have hk : (0 : ℝ) < numStates N y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  gcongr
  exact_mod_cast numStates_le_card N y

/-- **The loss is within `log k / p` of its sharp value** `max_c (m_c − 1/2)`
(`QLL.abs_semP_andAll_sub_le`). -/
theorem decided_loss_approx [Nonempty Ω] {p : ℝ} (hp : 0 < p) (y : X G) (P : Set Ω) :
    |decidedLoss N p y P - QLL.semInf (atoms N y P) (decidedFormula N y)|
      ≤ Real.log (numStates N y) / p :=
  QLL.abs_semP_andAll_sub_le hp _

/-! ## Soft states and a trainable loss -/

section Soft

variable {Ω : Type*} [Fintype Ω] {K : ℕ}

open scoped Classical in
/-- Soft atoms of a soft assignment `k : Ω → Fin K → ℝ`: the soft mixing count minus `1/2`. -/
noncomputable def softAtoms (k : Ω → Fin K → ℝ) (P : Set Ω) : Fin K → ℝ := fun c =>
  (∑ ω, if ω ∈ P then k ω c else 0) * (∑ ω, if ω ∈ P then 0 else k ω c) - 1 / 2

/-- **The loss is smooth in the parameters** whenever the soft assignment is. -/
theorem loss_contDiff {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {m : WithTop ℕ∞}
    (k : Θ → Ω → Fin K → ℝ) (hk : ∀ ω c, ContDiff ℝ m fun θ => k θ ω c) (P : Set Ω) (p : ℝ)
    (φ : QLL.Formula K) : ContDiff ℝ m fun θ => QLL.semP p (softAtoms (k θ) P) φ := by
  refine (QLL.semP_contDiff p φ).comp (contDiff_pi.2 fun c => ?_)
  simp only [softAtoms]
  refine (ContDiff.mul (ContDiff.sum fun ω _ => ?_) (ContDiff.sum fun ω _ => ?_)).sub
    contDiff_const
  · split_ifs
    exacts [hk ω c, contDiff_const]
  · split_ifs
    exacts [contDiff_const, hk ω c]

end Soft

open scoped Classical in
/-- The hard assignment of the states of `y`, indexed by `Fin k`. -/
noncomputable def hard (y : X G) : Ω → Fin (numStates N y) → ℝ := fun ω i =>
  if (⟦ω⟧ : St N y) = (stateEquiv N y).symm i then 1 else 0

/-- **On hard assignments the soft atoms are the atoms.** -/
theorem softAtoms_hard (y : X G) (P : Set Ω) : softAtoms (hard N y) P = atoms N y P := by
  funext i
  simp only [softAtoms, hard, atoms, mixing]
  push_cast
  congr 2 <;>
  · rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω ∈ P <;> by_cases h2 : (⟦ω⟧ : St N y) = (stateEquiv N y).symm i <;>
      simp [h1, h2]

end Γ
