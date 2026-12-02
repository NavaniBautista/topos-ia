/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Learning
import ToposIA.Information
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set

/-!
# Logic ↔ information

A proposition `P` is also a partition of the samples, its **label** `labelOf P` (in `P` or not). The
two readings of a point `y` of the site meet here:

* `decided_iff_le_label`: `y` decides `P` iff the states of `y` refine the label of `P`;
* `condEnt_of_decided`, `mutualInfo_of_decided`: **if `y` decides `P`, it has full information about
  it**: `H(P | y) = 0` and `I(y ; P) = H(P)`. The proof is Shannon's chain rule (the cocycle),
  nothing else.
* `decided_iff_mutualInfo`: **conversely**, for a law that charges every sample, full information
  means deciding: `y` decides `P` iff `I(y ; P) = H(P)`. The proof: zero entropy forces a law onto a
  single block (`same_block_of_Hs_eq_zero`), and zero conditional entropy forces every block of `y`
  into a block of `P` (`le_of_condEnt_eq_zero`).
-/

namespace Γ

open VigneauxSite

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} [Fintype Ω] (ε : Ω → ∀ b, Input b → E b)

/-- The label of a proposition: the partition into `P` and `¬P`. -/
def labelOf (P : Set Ω) : Setoid Ω := Setoid.ker (· ∈ P)

omit [Fintype Ω] in
theorem decided_iff_le_label (y : X G) (P : Set Ω) :
    Decided f w ε y P ↔ states f w ε y ≤ labelOf P := by
  rw [decided_iff_separates]
  constructor
  · intro h ω ω' (e : obs f w ε y ω = obs f w ε y ω')
    change (ω ∈ P) = (ω' ∈ P)
    by_contra hne
    by_cases hω : ω ∈ P
    · have hω' : ω' ∉ P := fun h' => hne (by simp [hω, h'])
      exact h ω ω' hω hω' e
    · have hω' : ω' ∈ P := by by_contra h'; exact hne (by simp [hω, h'])
      exact h ω' ω hω' hω e.symm
  · intro h ω ω' hω hω' e
    have : (ω ∈ P) = (ω' ∈ P) := h e
    exact hω' (this ▸ hω)

/-- Conditioning on a finer partition leaves no uncertainty: `r ≤ L → H(L | r) = 0` (chain rule). -/
theorem condEnt_eq_zero {p : Ω → ℝ} (hp : IsLaw p) {r L : Setoid Ω} (h : r ≤ L) :
    condEnt p L r = 0 := by
  have := cocycle hp r L
  rw [inf_eq_left.2 h] at this
  unfold condEnt
  linarith

/-- **A point that decides `P` has full information about it**: `H(P | y) = 0`. -/
theorem condEnt_of_decided {p : Ω → ℝ} (hp : IsLaw p) {y : X G} {P : Set Ω}
    (hd : Decided f w ε y P) :
    condEnt p (labelOf P) (states f w ε y) = 0 :=
  condEnt_eq_zero hp ((decided_iff_le_label f w ε y P).1 hd)

/-- … equivalently `I(y ; P) = H(P)`. -/
theorem mutualInfo_of_decided {p : Ω → ℝ} (hp : IsLaw p) {y : X G} {P : Set Ω}
    (hd : Decided f w ε y P) :
    mutualInfo p (states f w ε y) (labelOf P) = Hs p (labelOf P) := by
  unfold mutualInfo
  rw [condEnt_of_decided f w ε hp hd, sub_zero]

/-! ## The converse: full information means deciding -/

open scoped Classical in
lemma mass_pos_of_pos {q : Ω → ℝ} (hq : IsLaw q) (r : Setoid Ω) {ω : Ω} (h : 0 < q ω) :
    0 < Entropy.mass q (Quotient.mk r) (Quotient.mk r ω) := by
  unfold Entropy.mass
  exact lt_of_lt_of_le h (Finset.single_le_sum (f := q) (fun ω _ => hq.nonneg ω)
    (Finset.mem_filter.2 ⟨Finset.mem_univ ω, rfl⟩))

open scoped Classical in
/-- A block of positive mass under a law of zero entropy has mass `1`. -/
lemma mass_eq_one_of_Hs_eq_zero {q : Ω → ℝ} (hq : IsLaw q) (r : Setoid Ω) (h : Hs q r = 0)
    (c : Quotient r)
    (hc : 0 < Entropy.mass q (Quotient.mk r) c) : Entropy.mass q (Quotient.mk r) c = 1 := by
  have hle : Entropy.mass q (Quotient.mk r) c ≤ 1 := hq.sum_one ▸ Entropy.mass_le_sum hq.nonneg _ c
  have hterm : Real.negMulLog (Entropy.mass q (Quotient.mk r) c) = 0 := by
    have hnn : ∀ x ∈ (Finset.univ : Finset (Quotient r)),
        0 ≤ Real.negMulLog (Entropy.mass q (Quotient.mk r) x) :=
      fun x _ => Real.negMulLog_nonneg (Entropy.mass_nonneg hq.nonneg _ x)
        (hq.sum_one ▸ Entropy.mass_le_sum hq.nonneg _ x)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h c (Finset.mem_univ c)
  by_contra hne
  have hlt : Entropy.mass q (Quotient.mk r) c < 1 := lt_of_le_of_ne hle hne
  have : 0 < Real.negMulLog (Entropy.mass q (Quotient.mk r) c) := by
    rw [Real.negMulLog_def]
    have := Real.log_neg hc hlt
    nlinarith
  linarith

open scoped Classical in
/-- **Zero entropy puts a law on a single block.** -/
lemma same_block_of_Hs_eq_zero {q : Ω → ℝ} (hq : IsLaw q) (r : Setoid Ω) (h : Hs q r = 0) {ω ω' : Ω}
    (hω : 0 < q ω) (hω' : 0 < q ω') : r ω ω' := by
  set c := Quotient.mk r ω
  set c' := Quotient.mk r ω'
  have h1 := mass_eq_one_of_Hs_eq_zero hq r h c (mass_pos_of_pos hq r hω)
  have h2 := mass_eq_one_of_Hs_eq_zero hq r h c' (mass_pos_of_pos hq r hω')
  by_contra hne
  have hcc : c ≠ c' := fun e => hne (Quotient.exact e)
  have hsum : Entropy.mass q (Quotient.mk r) c + Entropy.mass q (Quotient.mk r) c' ≤ 1 := by
    rw [← hq.sum_one, ← Entropy.sum_mass q (Quotient.mk r), ← Finset.sum_pair hcc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ => Entropy.mass_nonneg hq.nonneg _ x
  linarith

open scoped Classical in
/-- **Zero conditional entropy forces refinement**, for a law that charges every sample:
`H(L | r) = 0 → r ≤ L`. -/
theorem le_of_condEnt_eq_zero {p : Ω → ℝ} (hp : IsLaw p) (hpos : ∀ ω, 0 < p ω) {r L : Setoid Ω}
    (h : condEnt p L r = 0) : r ≤ L := by
  intro ω ω' hr
  set c := Quotient.mk r ω
  have hc : 0 < Entropy.mass p (Quotient.mk r) c := mass_pos_of_pos hp r (hpos ω)
  have hlaw := isLaw_cond hp r c hc.ne'
  -- every term of the average is non-negative, so the term of `c` vanishes
  have hnn : ∀ x ∈ (Finset.univ : Finset (Quotient r)),
      0 ≤ Entropy.mass p (Quotient.mk r) x * Hs (Entropy.cond p (Quotient.mk r) x) L := by
    intro x _
    by_cases hx : Entropy.mass p (Quotient.mk r) x = 0
    · rw [hx, zero_mul]
    · exact mul_nonneg (Entropy.mass_nonneg hp.nonneg _ x) (Hs_nonneg (isLaw_cond hp r x hx) L)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h c (Finset.mem_univ c)
  have hH : Hs (Entropy.cond p (Quotient.mk r) c) L = 0 :=
    (mul_eq_zero.1 hterm).resolve_left hc.ne'
  have hcond : ∀ ω₀, Quotient.mk r ω₀ = c → 0 < Entropy.cond p (Quotient.mk r) c ω₀ := by
    intro ω₀ e
    simp only [Entropy.cond, e, if_true]
    exact div_pos (hpos ω₀) hc
  exact same_block_of_Hs_eq_zero hlaw L hH (hcond ω rfl) (hcond ω' (Quotient.sound hr).symm)

/-- **Deciding is having full information**, for a law that charges every sample. -/
theorem decided_iff_mutualInfo {p : Ω → ℝ} (hp : IsLaw p) (hpos : ∀ ω, 0 < p ω) (y : X G)
    (P : Set Ω) :
    Decided f w ε y P ↔ mutualInfo p (states f w ε y) (labelOf P) = Hs p (labelOf P) := by
  refine ⟨mutualInfo_of_decided f w ε hp, fun h => (decided_iff_le_label f w ε y P).2 ?_⟩
  refine le_of_condEnt_eq_zero hp hpos ?_
  unfold mutualInfo at h
  linarith

end Γ
