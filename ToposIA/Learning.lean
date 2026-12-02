import ToposIA.Logic
import ToposIA.QLL

/-!
# Learning: "the layer decides `P`" as a loss

The logic of a point `y` of the site (`ToposIA.Logic`) becomes a differentiable objective through quantitative
linear logic (Flinkow et al., `ToposIA.QLL`). For every state `c` of `y` let the **mixing atom** be
`m_c = #(P ∩ c) · #(¬P ∩ c) ≥ 0`; the formula `φ_y = ⋀_c m_c` (lower is truer) says "no state mixes `P` and `¬P`".

Main results.

* `decided_iff_semB`: `y` decides `P` iff `φ_y` is true in the Boolean semantics of QLL;
* `decided_iff_semInf`: … iff its sharp value is `≤ 0` (soundness, Flinkow Thm 3.7);
* `decided_loss_approx`: the smooth value at hardness `p` is within `k · log 2 / p` of the sharp one, `k` the number
  of states.

**Caveat.** The value is smooth *in the atoms*, but the atoms are integer counts built from exact equality of states,
so this is **not** a loss differentiable in the weights `w`. Making it trainable needs soft states (e.g. soft
cluster assignments), which is not formalized here.
-/

open Finset

namespace QLL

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

open scoped Classical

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
    refine Set.eq_empty_iff_forall_notMem.2 fun s ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩ => h ω ω' hω hω' (e.trans e'.symm)

/-- The states of `y`, as a finite type. -/
abbrev St (y : X G) := Quotient (states f w ε y)

/-- The mixing atom of a state: number of samples of `P` in it times number of samples of `¬P` in it. -/
noncomputable def mixing (y : X G) (P : Set Ω) (c : St f w ε y) : ℝ :=
  ((univ.filter fun ω => (⟦ω⟧ : St f w ε y) = c ∧ ω ∈ P).card *
    (univ.filter fun ω => (⟦ω⟧ : St f w ε y) = c ∧ ω ∉ P).card : ℕ)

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

/-- The mixing atoms indexed by `Fin k`, `k` the number of states. -/
noncomputable def atoms (y : X G) (P : Set Ω) : Fin (Fintype.card (St f w ε y)) → ℝ :=
  fun i => mixing f w ε y P ((Fintype.equivFin _).symm i)

/-- The QLL formula "no state mixes `P` and `¬P`", given a first atom (the network has at least one state). -/
noncomputable def decidedFormula (y : X G) (i : Fin (Fintype.card (St f w ε y))) :
    QLL.Formula (Fintype.card (St f w ε y)) :=
  QLL.andAll i

/-- **`y` decides `P` iff the QLL formula `⋀_c m_c` is true in the Boolean semantics.** -/
theorem decided_iff_semB (y : X G) (P : Set Ω) (i) :
    Decided f w ε y P ↔ QLL.semB (atoms f w ε y P) (decidedFormula f w ε y i) := by
  rw [decidedFormula, QLL.semB_andAll, decided_iff_mixing]
  exact ⟨fun h j => h _, fun h c => by simpa [atoms] using h (Fintype.equivFin _ c)⟩

/-- … iff its sharp value is `≤ 0` (Flinkow Thm 3.7). -/
theorem decided_iff_semInf (y : X G) (P : Set Ω) (i) :
    Decided f w ε y P ↔ QLL.semInf (atoms f w ε y P) (decidedFormula f w ε y i) ≤ 0 := by
  rw [decided_iff_semB, QLL.soundness]

/-- **The smooth loss approximates the sharp criterion with an explicit rate**: at hardness `p`, within
`k · log 2 / p`, `k` the number of states of `y`. -/
theorem decided_loss_approx {p : ℝ} (hp : 0 < p) (y : X G) (P : Set Ω) (i) :
    |QLL.semP p (atoms f w ε y P) (decidedFormula f w ε y i) - QLL.semInf (atoms f w ε y P) (decidedFormula f w ε y i)|
      ≤ Fintype.card (St f w ε y) * (Real.log 2 / p) := by
  have := QLL.approx hp (atoms f w ε y P) (decidedFormula f w ε y i)
  rwa [decidedFormula, QLL.size_andAll] at this

end Γ
