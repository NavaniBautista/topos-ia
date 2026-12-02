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
quantitative linear logic (Flinkow et al., `ToposIA.QLL`). For every state `c` of `y` let the
**mixing atom** be `m_c = #(P ∩ c) · #(¬P ∩ c) ≥ 0`; the formula `φ_y = ⋀_c m_c` (lower is truer)
says "no state mixes `P` and `¬P`".

Main results.

* `decided_iff_semB`: `y` decides `P` iff `φ_y` is true in the Boolean semantics of QLL;
* `decided_iff_semInf`: … iff its sharp value is `≤ 0` (soundness, Flinkow Thm 3.7);
* `decided_loss_approx`: the smooth value at hardness `p` is within `k · log 2 / p` of the sharp
  one, `k` the number of states.

**Trainability.** The atoms above are integer counts, so they do not vary with the weights. A
trainable version uses **soft states**: a soft assignment `k(θ) : Ω → Fin K → ℝ` of samples to `K`
states, depending on parameters `θ` (e.g. a softmax over cluster scores computed from the
activities).

* `semP_contDiff`: the smooth QLL semantics is `C^n` in the atoms, for every `n`;
* `softAtoms`: soft mixing atoms `(Σ_{ω∈P} k ω c)(Σ_{ω∉P} k ω c)`;
* `softAtoms_hard`: on the hard assignment of the states of `y` they are exactly the mixing atoms
  `atoms y P`;
* `loss_contDiff`: **the loss `θ ↦ ⟦⋀_c m_c⟧_p (k θ)` is `C^n` in `θ` as soon as `k` is**.

So the hard criterion "`y` decides `P`" (`decided_iff_semInf`) is the hard, `p → ∞` corner of a
smooth loss, with the rate `k · log 2 / p` of `decided_loss_approx`.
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

variable {k : ℕ}

/-- The conjunction of the atoms of a list (with a first atom). -/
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

/-- The conjunction of all `k` atoms. -/
def andAll (i : Fin k) : Formula k := andList i (List.finRange k)

theorem semB_andAll (y : Fin k → ℝ) (i : Fin k) : semB y (andAll i) ↔ ∀ j, y j ≤ 0 := by
  rw [andAll, semB_andList]
  exact ⟨fun h j => h j (List.mem_cons_of_mem _ (List.mem_finRange j)), fun h j _ => h j⟩

theorem size_andAll (i : Fin k) : (andAll i).size = k := by
  rw [andAll, size_andList, List.length_finRange]

end QLL

namespace Γ


variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} [Fintype Ω] (ε : Ω → ∀ b, Input b → E b)

omit [Fintype Ω] in
/-- `y` decides `P` iff no two samples on either side of `P` share a state. -/
theorem decided_iff_separates (y : X G) (P : Set Ω) :
    Decided f w ε y P ↔ ∀ ω ω', ω ∈ P → ω' ∉ P → obs f w ε y ω ≠ obs f w ε y ω' := by
  unfold Decided Graded.mixed
  constructor
  · intro h ω ω' hω hω' e
    exact (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨⟨ω, hω, rfl⟩, ⟨ω', hω', e.symm⟩⟩
  · intro h
    refine Set.eq_empty_iff_forall_notMem.2
      fun s ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩ => h ω ω' hω hω' (e.trans e'.symm)

/-- The states of `y`, as a finite type. -/
abbrev St (y : X G) := Quotient (states f w ε y)

open scoped Classical in
/-- The mixing atom of a state: number of samples of `P` in it times number of samples of `¬P` in
it. -/
noncomputable def mixing (y : X G) (P : Set Ω) (c : St f w ε y) : ℝ :=
  ((univ.filter fun ω => (⟦ω⟧ : St f w ε y) = c ∧ ω ∈ P).card *
    (univ.filter fun ω => (⟦ω⟧ : St f w ε y) = c ∧ ω ∉ P).card : ℕ)

open scoped Classical in
lemma mixing_nonpos_iff (y : X G) (P : Set Ω) (c : St f w ε y) :
    mixing f w ε y P c ≤ 0 ↔
      ¬ ∃ ω ω', (⟦ω⟧ : St f w ε y) = c ∧ ω ∈ P ∧ (⟦ω'⟧ : St f w ε y) = c ∧ ω' ∉ P := by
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
    Decided f w ε y P ↔ ∀ c, mixing f w ε y P c ≤ 0 := by
  rw [decided_iff_separates]
  simp_rw [mixing_nonpos_iff]
  constructor
  · rintro h c ⟨ω, ω', hc, hP, hc', hP'⟩
    exact h ω ω' hP hP' (Quotient.exact (hc.trans hc'.symm))
  · intro h ω ω' hP hP' e
    exact h ⟦ω⟧ ⟨ω, ω', rfl, hP, (Quotient.sound e).symm, hP'⟩

open scoped Classical in
/-- The mixing atoms indexed by `Fin k`, `k` the number of states. -/
noncomputable def atoms (y : X G) (P : Set Ω) : Fin (Fintype.card (St f w ε y)) → ℝ :=
  fun i => mixing f w ε y P ((Fintype.equivFin _).symm i)

open scoped Classical in
/-- The QLL formula "no state mixes `P` and `¬P`", given a first atom (the network has at least one
state). -/
noncomputable def decidedFormula (y : X G) (i : Fin (Fintype.card (St f w ε y))) :
    QLL.Formula (Fintype.card (St f w ε y)) :=
  QLL.andAll i

open scoped Classical in
/-- **`y` decides `P` iff the QLL formula `⋀_c m_c` is true in the Boolean semantics.** -/
theorem decided_iff_semB (y : X G) (P : Set Ω) (i) :
    Decided f w ε y P ↔ QLL.semB (atoms f w ε y P) (decidedFormula f w ε y i) := by
  rw [decidedFormula, QLL.semB_andAll, decided_iff_mixing]
  exact ⟨fun h j => h _, fun h c => by simpa [atoms] using h (Fintype.equivFin _ c)⟩

open scoped Classical in
/-- … iff its sharp value is `≤ 0` (Flinkow Thm 3.7). -/
theorem decided_iff_semInf (y : X G) (P : Set Ω) (i) :
    Decided f w ε y P ↔ QLL.semInf (atoms f w ε y P) (decidedFormula f w ε y i) ≤ 0 := by
  rw [decided_iff_semB, QLL.soundness]

open scoped Classical in
/-- **The smooth loss approximates the sharp criterion with an explicit rate**: at hardness `p`,
within `k · log 2 / p`, `k` the number of states of `y`. -/
theorem decided_loss_approx {p : ℝ} (hp : 0 < p) (y : X G) (P : Set Ω) (i) :
    |QLL.semP p (atoms f w ε y P) (decidedFormula f w ε y i) - QLL.semInf (atoms f w ε y P)
        (decidedFormula f w ε y i)|
      ≤ Fintype.card (St f w ε y) * (Real.log 2 / p) := by
  have := QLL.approx hp (atoms f w ε y P) (decidedFormula f w ε y i)
  rwa [decidedFormula, QLL.size_andAll] at this

/-! ## Soft states and a trainable loss -/

section Soft

variable {Ω : Type*} [Fintype Ω] {K : ℕ}

open scoped Classical in
/-- Soft mixing atoms of a soft assignment `k : Ω → Fin K → ℝ`. -/
noncomputable def softAtoms (k : Ω → Fin K → ℝ) (P : Set Ω) : Fin K → ℝ := fun c =>
  (∑ ω, if ω ∈ P then k ω c else 0) * (∑ ω, if ω ∈ P then 0 else k ω c)

open scoped Classical in
/-- **The loss is smooth in the parameters** whenever the soft assignment is. -/
theorem loss_contDiff {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {m : WithTop ℕ∞}
    (k : Θ → Ω → Fin K → ℝ) (hk : ∀ ω c, ContDiff ℝ m fun θ => k θ ω c) (P : Set Ω) (p : ℝ)
    (φ : QLL.Formula K) : ContDiff ℝ m fun θ => QLL.semP p (softAtoms (k θ) P) φ := by
  refine (QLL.semP_contDiff p φ).comp (contDiff_pi.2 fun c => ?_)
  simp only [softAtoms]
  refine ContDiff.mul (ContDiff.sum fun ω _ => ?_) (ContDiff.sum fun ω _ => ?_)
  · split_ifs
    exacts [hk ω c, contDiff_const]
  · split_ifs
    exacts [contDiff_const, hk ω c]

end Soft

open scoped Classical in
/-- The hard assignment of the states of `y`, indexed by `Fin k`. -/
noncomputable def hard (y : X G) : Ω → Fin (Fintype.card (St f w ε y)) → ℝ := fun ω i =>
  if (⟦ω⟧ : St f w ε y) = (Fintype.equivFin _).symm i then 1 else 0

open scoped Classical in
/-- **On hard assignments the soft atoms are the mixing atoms.** -/
theorem softAtoms_hard (y : X G) (P : Set Ω) : softAtoms (hard f w ε y) P = atoms f w ε y P := by
  funext i
  simp only [softAtoms, hard, atoms, mixing]
  push_cast
  congr 1
  · rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω ∈ P <;> by_cases h2 : (⟦ω⟧ : St f w ε y) = (Fintype.equivFin _).symm i <;>
      simp [h1, h2]
  · rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : ω ∈ P <;> by_cases h2 : (⟦ω⟧ : St f w ε y)
        = (Fintype.equivFin _).symm i <;> simp [h1, h2]

end Γ
