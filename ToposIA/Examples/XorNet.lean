/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Gluing
import ToposIA.Learning
import ToposIA.Bridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-!
# `XorNet`: data and noise, a merge that destroys information

Noise is modelled as **one more input layer**: a stochastic network is a deterministic network some
of whose inputs are random. The sample space is then `data × noise`, and a proposition about the
data is a set that ignores the noise. With continuous, injective layers and no noise every layer
separates every sample (all propositions are decided everywhere), so noise or quantization is what
makes the logic and the information non-trivial.

The network `xn` (all activities in `Bool`):

```
  0 (data d) ──→ 3 = d          (a copy)
  0 ──┐
      ├──→ 2 = d xor n           (convergent: tips 0 and 1)
  1 (noise n) ┘
```

**Where the tang sits.** In the poset `X xn` the tang of `2` lies *above* its two tips `0`, `1` and
above the merge layer `2`: BB's fork `a′ → A★ → A ← a` has its arrows going up in `X`
(`tip_le_tang`, `lpt_le_tang`). The state of the tang is the pair `(d, n)` with everything computed
from it; the merge function then turns the pair into `d xor n`. Deciding only goes up
(`decided_mono`) and information only grows up (`mutualInfo_monotone`).

So the data layer `0`, an input and a tip, is neither maximal nor minimal: it lies below the tang,
and its copy `3` lies below it (`input_tip_not_extremal`). The converses of `isMax_cases` and
`isMin_cases` fail, and `input_isMax` needs its hypothesis `¬ Tip a`.

* `decided_tang`: the tang decides **every** proposition: its tips are both inputs. This does not
  depend on the merge function.
* For `P = "d = true"`: the data layer decides `P` (`decided_data`); the merge `2 = d xor n`, below
  the tang, does **not** (`not_decided_xor`): the samples `(0, 0)` and `(1, 1)` give it the same
  activity and differ in the data bit. No law on the samples is involved.
* In numbers (`merge_destroys_information`, uniform law): `I(tang ; d) = I(data ; d) = log 2`,
  `I(d xor n ; d) = 0`. This is where the uniform noise matters: `d xor n` is then a one-time pad
  (Shannon 1949). With biased noise the merge still does not decide `d`, but it carries some
  information about it.

So **the merge function destroys what the tang knew**. Nothing is lost and then recovered: the data
layer and the merge are incomparable, and the tang lies above both.

For `Q = "d xor n"` (`synergy`): neither tip decides `Q`, a property of the pair; the tang does.
This is the canonical example of synergy in the partial information decomposition of Williams–Beer
(*Nonnegative decomposition of multivariate information*, arXiv:1004.2515, 2010), not a new
phenomenon.

`excluded_middle_fails`: for `U = "P is undecided"`, `U ∨ ¬U` is false at the tang. This is an
instance of `DoubleNeg.notMem_sup_compl`: excluded middle fails in the truth values of every poset
with two comparable points, so it shows only that `U` is neither `⊥` nor `⊤`
(`undecided_nontrivial`).

The companion example `ToposIA.Examples.TipNet` shows that the tang is not the limit of its tips.
-/

open CategoryTheory

namespace Γ

namespace XorNet

/-- The network: `0 → 2`, `1 → 2`, `0 → 3`. -/
abbrev xn : Γ := ofEdges 4 [(0, 2), (1, 2), (0, 3)] (by decide)

lemma conv_two : Conv (G := xn) 2 := by decide

/-- **Not every input is maximal, not every tip is minimal.** The data layer `0` is an input and a
tip of the merge `2`: it lies below the tang of `2`, and its copy `3` lies below it. -/
theorem input_tip_not_extremal :
    Input (G := xn) 0 ∧ Tip (G := xn) 0 ∧
      ¬ IsMax (lpt (G := xn) 0) ∧ ¬ IsMin (lpt (G := xn) 0) := by
  refine ⟨by decide, ⟨2, by decide, conv_two⟩, fun h => ?_, fun h => ?_⟩
  · have e := le_antisymm (tip_le_tang conv_two (by decide : xn.adj 0 2))
      (h (tip_le_tang conv_two (by decide : xn.adj 0 2)))
    have e1 := congrArg Subtype.val e
    simp at e1
  · have e : (0 : Fin 4) = 3 := eq_of_le_lpt (by unfold Conv; decide)
      (h (lpt_le_pred (by unfold Conv; decide) (by decide : xn.adj 0 3)))
    exact absurd e (by decide)

/-- The layers: `2 = d xor n`, `3 = d`; the inputs are given by the data. -/
def f (b : Fin 4) (_ : Unit) (ins : {b' // xn.adj b' b} → Bool) : Bool :=
  if h : b = 2 then xor (ins ⟨0, h ▸ by decide⟩) (ins ⟨1, h ▸ by decide⟩)
  else if h3 : b = 3 then ins ⟨0, h3 ▸ by decide⟩ else false

/-- A sample is `(d, n)`; input `0` reads `d`, input `1` reads `n`. -/
def ε (ω : Bool × Bool) (b : Fin 4) (_ : Input (G := xn) b) : Bool := if b = 0 then ω.1 else ω.2

/-- The network `xn` fed with the samples `(d, n)`: every activity is a bit and there are no
weights. -/
abbrev net : Net xn (Bool × Bool) := ⟨fun _ => Bool, fun _ => Unit, f, fun _ => (), ε⟩

/-- `P = "the data bit is true"`. -/
def P : Set (Bool × Bool) := {ω | ω.1 = true}

lemma run_input (ω : Bool × Bool) {b : Fin 4} (hb : Input (G := xn) b) :
    val (run net ω) b = ε ω b hb := by
  have h := congrFun (congrFun (run_inputs net ω) b) hb
  simpa [inputs] using h

lemma run_0 (ω : Bool × Bool) : val (run net ω) 0 = ω.1 := by
  rw [run_input ω (by decide)]; rfl

lemma run_1 (ω : Bool × Bool) : val (run net ω) 1 = ω.2 := by
  rw [run_input ω (by decide)]; rfl

lemma run_2 (ω : Bool × Bool) : val (run net ω) 2 = xor ω.1 ω.2 := by
  rw [run_globalEq net ω 2 (by decide)]
  simp only [f, dite_true]
  rw [← run_0 ω, ← run_1 ω]

/-- Below the layer `2` there is only `2`. -/
lemma le_two {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 2) : b = 2 :=
  eq_of_le_lpt (by unfold Conv; decide) h

theorem decided_data : Decided net (lpt (G := xn) 0) P := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have := (obs_eq_iff net ω ω').1 e 0 le_rfl
  rw [run_0 ω, run_0 ω'] at this
  exact hω' (show ω'.1 = true by rw [← this]; exact hω)

theorem not_decided_xor : ¬ Decided net (lpt (G := xn) 2) P := by
  rw [decided_iff_separates]
  intro h
  refine h (true, true) (false, false) rfl (by simp [P]) ((obs_eq_iff _ _ _).2 fun b hb => ?_)
  obtain rfl := le_two hb
  rw [run_2, run_2]; rfl

/-- **The tang of `2` tells the four samples apart.** Its tips are the two inputs, so two samples
with the same state at the tang have the same data bit and the same noise bit. -/
theorem tang_injective : Function.Injective (obs net (tang conv_two)) := by
  intro ω ω' e
  have h0 := (obs_eq_iff net ω ω').1 e 0 (tip_le_tang conv_two (by decide))
  have h1 := (obs_eq_iff net ω ω').1 e 1 (tip_le_tang conv_two (by decide))
  rw [run_0, run_0] at h0
  rw [run_1, run_1] at h1
  exact Prod.ext h0 h1

/-- **The tang of `2` decides every proposition**, because it tells all the samples apart
(`decided_of_injective`). The merge function `f 2` plays no role. -/
theorem decided_tang (Q : Set (Bool × Bool)) :
    Decided net (tang conv_two) Q :=
  decided_of_injective net tang_injective Q

/-- **Not vacuous.** `P` is decided at the data layer and at the tang, not at the merge `d xor n`
below the tang. Nothing is lost and then recovered: deciding only goes up (`decided_mono`), the data
layer and the merge are incomparable, and the merge function destroys what the tang knew. -/
theorem nonvacuous :
    Decided net (lpt 0) P ∧ ¬ Decided net (lpt 2) P ∧ Decided net (tang conv_two) P :=
  ⟨decided_data, not_decided_xor, decided_tang P⟩

/-- In particular the layer `2` lies in the open "undecided", a non-trivial truth value of the
topos. -/
theorem undecided_nontrivial :
    lpt (G := xn) 2 ∈ undecided net P ∧ tang conv_two ∉ undecided net P :=
  ⟨not_decided_xor, fun h => h (decided_tang P)⟩

/-- **Excluded middle fails at the tang** for the truth value `U = "P is undecided"`: `U` contains
the merge `2`, which lies below the tang, but not the tang. An instance of
`DoubleNeg.notMem_sup_compl`: excluded middle fails in the truth values of every poset with two
comparable points (`DoubleNeg.notMem_sup_compl_Iic`), so this says nothing about the data beyond
`undecided_nontrivial`. -/
theorem excluded_middle_fails : tang conv_two ∉ undecided net P ⊔ (undecided net P)ᶜ :=
  DoubleNeg.notMem_sup_compl (lpt_le_tang conv_two) not_decided_xor fun h => h (decided_tang P)

theorem excluded_middle_ne_top :
    undecided net P ⊔ (undecided net P)ᶜ ≠ ⊤ :=
  fun h => excluded_middle_fails (h ▸ LowerSet.mem_top)

/-! ## Numbers: the merge destroys information -/

section Numbers

open VigneauxSite Real

/-- The uniform law on `data × noise`. -/
noncomputable def unif : Bool × Bool → ℝ := fun _ => 1 / 4

lemma isLaw_unif : IsLaw unif :=
  ⟨fun _ => by norm_num [unif], by simp [unif]⟩

lemma H_data : Entropy.H unif (fun ω : Bool × Bool => ω.1) = log 2 := by
  have h1 : (Finset.univ.filter fun x : Bool × Bool => x.1 = false).card = 2 := by decide
  have h2 : (Finset.univ.filter fun x : Bool × Bool => x.1 = true).card = 2 := by decide
  simp only [Entropy.H, Fintype.univ_bool, negMulLog, Entropy.mass, unif, one_div,
    Finset.sum_const, nsmul_eq_mul, neg_mul, Finset.sum_neg_distrib, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, h2, Nat.cast_ofNat,
    Finset.sum_singleton, h1, neg_add_rev]
  rw [show (2 : ℝ) * 4⁻¹ = 2⁻¹ by norm_num, Real.log_inv]; ring

lemma avg_xor_data :
    Entropy.avg unif (fun ω : Bool × Bool => xor ω.1 ω.2) (fun q => Entropy.H q (fun ω => ω.1)) =
      log 2 := by
  have h1 : (Finset.univ.filter fun x : Bool × Bool => ¬ x.1 = x.2).card = 2 := by decide
  have h2 : (Finset.univ.filter fun x : Bool × Bool => x.1 = x.2).card = 2 := by decide
  simp only [Entropy.avg, Fintype.univ_bool, Entropy.mass, unif, one_div, Finset.sum_const,
    nsmul_eq_mul, Entropy.H, negMulLog, Entropy.cond, neg_mul, Finset.sum_neg_distrib,
    Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, neg_add_rev, bne_iff_ne, ne_eq, h1, Nat.cast_ofNat, ite_not,
    bne_eq_false_iff_eq, h2]
  norm_num [Finset.sum_filter, Fintype.sum_prod_type]
  rw [one_div, Real.log_inv]; ring

lemma label_iff (ω ω' : Bool × Bool) :
    Quotient.mk (labelOf P) ω' = Quotient.mk (labelOf P) ω ↔ ω'.1 = ω.1 := by
  rw [Quotient.eq]
  change (ω' ∈ P) = (ω ∈ P) ↔ _
  simp only [P, Set.mem_ofPred_eq]
  cases ω'.1 <;> cases ω.1 <;> simp

open scoped Classical in
lemma Hs_label (q : Bool × Bool → ℝ) :
    Hs q (labelOf P) = Entropy.H q (fun ω : Bool × Bool => ω.1) :=
  H_congr_ker q label_iff

/-- **The entropy of the data bit is `log 2`.** -/
theorem entropy_P : Hs unif (labelOf P) = log 2 := by rw [Hs_label, H_data]

open scoped Classical in
/-- `info y`: what the point `y` of the site knows about the data bit, the mutual information
`I(states y ; P)` for the uniform law. -/
noncomputable abbrev info (y : X xn) : ℝ := mutualInfo unif (states net y) (labelOf P)

open scoped Classical in
/-- **The layer `d xor n` has no information at all about the data** (one-time pad):
`I(d xor n ; d) = 0`. -/
theorem mutualInfo_xor : info (lpt 2) = 0 := by
  have hk : ∀ ω ω' : Bool × Bool,
      Quotient.mk (states net (lpt (G := xn) 2)) ω =
        Quotient.mk (states net (lpt (G := xn) 2)) ω' ↔
      xor ω.1 ω.2 = xor ω'.1 ω'.2 := by
    intro ω ω'
    rw [Quotient.eq, states_layer, run_2, run_2]
  unfold info mutualInfo condEnt act
  rw [Entropy.avg_congr_ker unif hk]
  simp_rw [Hs_label]
  rw [avg_xor_data, H_data, sub_self]

/-- **The data layer and the tang have full information**: `I = H(d) = log 2`. -/
theorem mutualInfo_data_tang : info (lpt 0) = log 2 ∧ info (tang conv_two) = log 2 := by
  unfold info
  rw [mutualInfo_of_decided _ isLaw_unif decided_data,
      mutualInfo_of_decided _ isLaw_unif (decided_tang P),
    entropy_P]
  exact ⟨rfl, rfl⟩

/-- **The merge destroys what the tang knew.** The merge layer `2` lies below the tang. The tang
and the data layer carry `log 2` of information about the data bit; the merge `d xor n` carries none
(one-time pad). This agrees with `mutualInfo_monotone`: information only grows up the site, and here
it drops from the tang down to the merge. -/
theorem merge_destroys_information : lpt (G := xn) 2 ≤ tang conv_two ∧ info (lpt 0) = log 2 ∧
    info (tang conv_two) = log 2 ∧ info (lpt 2) = 0 ∧ 0 < log (2 : ℝ) :=
  ⟨lpt_le_tang conv_two, mutualInfo_data_tang.1, mutualInfo_data_tang.2, mutualInfo_xor,
    log_pos one_lt_two⟩

end Numbers

/-! ## Synergy: a label of the pair, not of either input -/

/-- `Q = "d xor n = true"`. -/
def Q : Set (Bool × Bool) := {ω | xor ω.1 ω.2 = true}

/-- Below the noise layer `1` there is only `1` (its edge into the convergent `2` is replaced by
the fork). -/
lemma le_one {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 1) : b = 1 :=
  eq_of_le_lpt (by unfold Conv; decide) h

/-- Below the data layer `0` there are only `0` and its copy `3`. -/
lemma le_zero {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 0) : b = 0 ∨ b = 3 := by
  rcases le_lpt_cases h with rfl | ⟨d, e, hd, h'⟩
  · exact .inl rfl
  · obtain rfl : d = 3 :=
      (by unfold Conv; decide : ∀ d : Fin 4, xn.adj 0 d → ¬ Conv (G := xn) d → d = 3) d e hd
    exact .inr (eq_of_le_lpt (by unfold Conv; decide) h')

lemma run_3 (ω : Bool × Bool) : val (run net ω) 3 = ω.1 := by
  rw [run_globalEq net ω 3 (by decide)]
  simp only [f]
  rw [← run_0 ω]
  rfl

/-- **Synergy at a merge** (the canonical example of Williams–Beer, arXiv:1004.2515). Neither tip
decides `d xor n`, a property of the pair; the tang, whose tips are both inputs, decides it
(`decided_tang`). -/
theorem synergy :
    ¬ Decided net (lpt 0) Q ∧ ¬ Decided net (lpt 1) Q ∧ Decided net (tang conv_two) Q := by
  refine ⟨?_, ?_, decided_tang Q⟩
  · rw [decided_iff_separates]
    intro h
    refine h (true, false) (true, true) rfl (by simp [Q]) ((obs_eq_iff _ _ _).2 fun b hb => ?_)
    rcases le_zero hb with rfl | rfl
    · rw [run_0, run_0]
    · rw [run_3, run_3]
  · rw [decided_iff_separates]
    intro h
    refine h (true, false) (false, false) rfl (by simp [Q])
      ((obs_eq_iff _ _ _).2 fun b hb => ?_)
    obtain rfl := le_one hb
    rw [run_1, run_1]

/-- **The merge decides `d xor n`**, its own activity: a proposition about what a point sees is
decided there and above (`decided_of_output`). With `synergy`: the merge and the tang decide
`d xor n`, the two inputs do not. -/
theorem decided_merge : Decided net (lpt (G := xn) 2) Q := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have := (obs_eq_iff net ω ω').1 e 2 le_rfl
  rw [run_2 ω, run_2 ω'] at this
  exact hω' (show xor ω'.1 ω'.2 = true by rw [← this]; exact hω)

/-! ## The loss sees it -/

/-- At hardness `10 > 2 log 4` the sign theorem applies to `xn` (four samples). -/
lemma hardness_ten : 2 * Real.log (Fintype.card (Bool × Bool)) < 10 := by
  have h : (Fintype.card (Bool × Bool) : ℝ) = 4 := by
    norm_num [Fintype.card_prod, Fintype.card_bool]
  rw [h]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]

/-- **The loss sees the one-time pad.** At hardness `10`, the loss of `P` is negative at the tang
and at least `1/2` at the merge `d xor n` (exactly `log 4 / 10 − 1/2` and `1/2 + log 2 / 10`,
checked by the oracle). -/
theorem loss_tang_merge :
    decidedLoss net 10 (tang conv_two) P < 0 ∧ 1 / 2 ≤ decidedLoss net 10 (lpt 2) P :=
  ⟨(decidedLoss_neg_iff_of_card _ hardness_ten _ P).2 (decided_tang P),
   half_le_decidedLoss _ (by norm_num) not_decided_xor⟩

end XorNet

end Γ
