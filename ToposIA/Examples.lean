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
# A concrete network: the theorems are not vacuous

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

* `decided_tang`: the tang decides **every** proposition: its tips are both inputs. This does not
  depend on the merge function.
* For `P = "d = true"`: the data layer decides `P` (`decided_data`); the merge `2 = d xor n`, below
  the tang, does **not** (`not_decided_xor`, one-time pad).
* In numbers (`merge_destroys_information`, uniform law): `I(tang ; d) = I(data ; d) = log 2`,
  `I(d xor n ; d) = 0`.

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

`TipNet.tang_not_limit` (below) shows that the tang is not the limit of its tips.
-/

open CategoryTheory

namespace Γ

namespace XorNet

/-- The network: `0 → 2`, `1 → 2`, `0 → 3`. -/
abbrev xn : Γ := ofEdges 4 [(0, 2), (1, 2), (0, 3)] (by decide)

lemma conv_two : Conv (G := xn) 2 := by decide

/-- The layers: `2 = d xor n`, `3 = d`; the inputs are given by the data. -/
def f (b : Fin 4) (_ : Unit) (ins : {b' // xn.adj b' b} → Bool) : Bool :=
  if h : b = 2 then xor (ins ⟨0, h ▸ by decide⟩) (ins ⟨1, h ▸ by decide⟩)
  else if h3 : b = 3 then ins ⟨0, h3 ▸ by decide⟩ else false

/-- A sample is `(d, n)`; input `0` reads `d`, input `1` reads `n`. -/
def ε (ω : Bool × Bool) (b : Fin 4) (_ : Input (G := xn) b) : Bool := if b = 0 then ω.1 else ω.2

/-- `P = "the data bit is true"`. -/
def P : Set (Bool × Bool) := {ω | ω.1 = true}

lemma run_input (ω : Bool × Bool) {b : Fin 4} (hb : Input (G := xn) b) :
    val (run (G := xn) f (fun _ => ()) ε ω) b = ε ω b hb := by
  have h := congrFun (congrFun (run_inputs (G := xn) f (fun _ => ()) ε ω) b) hb
  simpa [inputs] using h

lemma run_0 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 0 = ω.1 := by
  rw [run_input ω (by decide)]; rfl

lemma run_1 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 1 = ω.2 := by
  rw [run_input ω (by decide)]; rfl

lemma run_2 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 2 = xor ω.1 ω.2 := by
  rw [run_globalEq (G := xn) f (fun _ => ()) ε ω 2 (by decide)]
  simp only [f, dite_true]
  rw [← run_0 ω, ← run_1 ω]

/-- Below the layer `2` there is only `2`. -/
lemma le_two {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 2) : b = 2 :=
  eq_of_le_lpt (by unfold Conv; decide) h

theorem decided_data : Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) P := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 0 le_rfl
  rw [run_0 ω, run_0 ω'] at this
  exact hω' (show ω'.1 = true by rw [← this]; exact hω)

theorem not_decided_xor : ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2) P := by
  rw [decided_iff_separates]
  intro h
  refine h (true, true) (false, false) rfl (by simp [P]) ((obs_eq_iff _ _ _ _ _).2 fun b hb => ?_)
  obtain rfl := le_two hb
  rw [run_2, run_2]; rfl

/-- **The tang of `2` decides every proposition.** Its tips are the two inputs, so two samples with
the same state at the tang are equal. The merge function `f 2` plays no role. -/
theorem decided_tang (Q : Set (Bool × Bool)) :
    Decided (G := xn) f (fun _ => ()) ε (tang conv_two) Q := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have h0 := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 0 (tip_le_tang conv_two (by decide))
  have h1 := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 1 (tip_le_tang conv_two (by decide))
  rw [run_0, run_0] at h0
  rw [run_1, run_1] at h1
  exact hω' (Prod.ext h0 h1 ▸ hω)

/-- **Not vacuous.** `P` is decided at the data layer and at the tang, not at the merge `d xor n`
below the tang. Nothing is lost and then recovered: deciding only goes up (`decided_mono`), the data
layer and the merge are incomparable, and the merge function destroys what the tang knew. -/
theorem nonvacuous :
    Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) P ∧
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2) P ∧
    Decided (G := xn) f (fun _ => ()) ε (tang conv_two) P :=
  ⟨decided_data, not_decided_xor, decided_tang P⟩

/-- In particular the layer `2` lies in the open "undecided", a non-trivial truth value of the
topos. -/
theorem undecided_nontrivial :
    lpt (G := xn) 2 ∈ undecided (G := xn) f (fun _ => ()) ε P ∧
      tang conv_two ∉ undecided (G := xn) f (fun _ => ()) ε P :=
  ⟨not_decided_xor, fun h => h (decided_tang P)⟩

/-- **Excluded middle fails at the tang** for the truth value `U = "P is undecided"`: `U` contains
the merge `2`, which lies below the tang, but not the tang. An instance of
`DoubleNeg.notMem_sup_compl`: excluded middle fails in the truth values of every poset with two
comparable points (`DoubleNeg.notMem_sup_compl_Iic`), so this says nothing about the data beyond
`undecided_nontrivial`. -/
theorem excluded_middle_fails :
    tang conv_two ∉ undecided (G := xn) f (fun _ => ()) ε P ⊔
      (undecided (G := xn) f (fun _ => ()) ε P)ᶜ :=
  DoubleNeg.notMem_sup_compl (lpt_le_tang conv_two) not_decided_xor fun h => h (decided_tang P)

theorem excluded_middle_ne_top :
    undecided (G := xn) f (fun _ => ()) ε P ⊔ (undecided (G := xn) f (fun _ => ()) ε P)ᶜ ≠ ⊤ :=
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
/-- **The layer `d xor n` has no information at all about the data** (one-time pad):
`I(d xor n ; d) = 0`. -/
theorem mutualInfo_xor :
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2)) (labelOf P) = 0 := by
  have hk : ∀ ω ω' : Bool × Bool,
      Quotient.mk (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2)) ω =
        Quotient.mk (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2)) ω' ↔
      xor ω.1 ω.2 = xor ω'.1 ω'.2 := by
    intro ω ω'
    rw [Quotient.eq, states_layer, run_2, run_2]
  unfold mutualInfo condEnt act
  rw [Entropy.avg_congr_ker unif hk]
  simp_rw [Hs_label]
  rw [avg_xor_data, H_data, sub_self]

/-- **The data layer and the tang have full information**: `I = H(d) = log 2`. -/
theorem mutualInfo_data_tang :
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0)) (labelOf P) = log 2 ∧
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (tang conv_two)) (labelOf P) = log 2 := by
  rw [mutualInfo_of_decided _ _ _ isLaw_unif decided_data,
      mutualInfo_of_decided _ _ _ isLaw_unif (decided_tang P),
    entropy_P]
  exact ⟨rfl, rfl⟩

/-- **The merge destroys what the tang knew.** The merge layer `2` lies below the tang. The tang
and the data layer carry `log 2` of information about the data bit; the merge `d xor n` carries none
(one-time pad). This agrees with `mutualInfo_monotone`: information only grows up the site, and here
it drops from the tang down to the merge. -/
theorem merge_destroys_information :
    lpt (G := xn) 2 ≤ tang conv_two ∧
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0)) (labelOf P) = log 2 ∧
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (tang conv_two)) (labelOf P) = log 2 ∧
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2)) (labelOf P) = 0 ∧
    0 < log (2 : ℝ) :=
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

lemma run_3 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 3 = ω.1 := by
  rw [run_globalEq (G := xn) f (fun _ => ()) ε ω 3 (by decide)]
  simp only [f]
  rw [← run_0 ω]
  rfl

/-- **Synergy at a merge** (the canonical example of Williams–Beer, arXiv:1004.2515). Neither tip
decides `d xor n`, a property of the pair; the tang, whose tips are both inputs, decides it
(`decided_tang`). -/
theorem synergy :
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) Q ∧
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 1) Q ∧
    Decided (G := xn) f (fun _ => ()) ε (tang conv_two) Q := by
  refine ⟨?_, ?_, decided_tang Q⟩
  · rw [decided_iff_separates]
    intro h
    refine h (true, false) (true, true) rfl (by simp [Q]) ((obs_eq_iff _ _ _ _ _).2 fun b hb => ?_)
    rcases le_zero hb with rfl | rfl
    · rw [run_0, run_0]
    · rw [run_3, run_3]
  · rw [decided_iff_separates]
    intro h
    refine h (true, false) (false, false) rfl (by simp [Q])
      ((obs_eq_iff _ _ _ _ _).2 fun b hb => ?_)
    obtain rfl := le_one hb
    rw [run_1, run_1]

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
    decidedLoss (G := xn) f (fun _ => ()) ε 10 (tang conv_two) P < 0 ∧
    1 / 2 ≤ decidedLoss (G := xn) f (fun _ => ()) ε 10 (lpt (G := xn) 2) P :=
  ⟨(decidedLoss_neg_iff_of_card _ _ _ hardness_ten _ P).2 (decided_tang P),
   half_le_decidedLoss _ _ _ (by norm_num) not_decided_xor⟩

end XorNet

/-! ## The tang is not the limit of its tips -/

namespace TipNet

/-- The network `tn`: `0 → 1`, `0 → 2`, `1 → 2`, `2 → 3`, `0 → 3`. Layer `2` is convergent (from
`0, 1`) and is itself a tip of the convergent layer `3` (from `0, 2`). -/
abbrev tn : Γ := ofEdges 4 [(0, 1), (0, 2), (1, 2), (2, 3), (0, 3)] (by decide)

lemma conv_three : Conv (G := tn) 3 := by decide

/-- `1 = copy of 0`, `2 = 0 ∧ 1`, the rest constant. -/
def f (b : Fin 4) (_ : Unit) (ins : {b' // tn.adj b' b} → Bool) : Bool :=
  if h : b = 1 then ins ⟨0, h ▸ by decide⟩
  else if h2 : b = 2 then ins ⟨0, h2 ▸ by decide⟩ && ins ⟨1, h2 ▸ by decide⟩ else false

/-- Below the tip `2` there is only `2`. -/
lemma le_two {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 2) : b = 2 :=
  eq_of_le_lpt (by unfold Conv; decide) h

/-- Below the tip `0` there are only `0` and its copy `1`. -/
lemma le_zero {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 0) : b = 0 ∨ b = 1 := by
  rcases le_lpt_cases h with rfl | ⟨d, e, hd, h'⟩
  · exact .inl rfl
  · obtain rfl : d = 1 :=
      (by unfold Conv; decide : ∀ d : Fin 4, tn.adj 0 d → ¬ Conv (G := tn) d → d = 1) d e hd
    exact .inr (eq_of_le_lpt (by unfold Conv; decide) h')

lemma two_le_tang : lpt (G := tn) 2 ≤ tang conv_three := tip_le_tang conv_three (by decide)
lemma zero_le_tang : lpt (G := tn) 0 ≤ tang conv_three := tip_le_tang conv_three (by decide)

/-- The tip `2` with activity `true`. -/
def tipTwoPass : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 2) :=
  ⟨fun _ => true, fun b hin => by
    obtain ⟨b, hb⟩ := b
    obtain rfl := le_two hb
    exact absurd (hin.2 0 (by exact (by decide : tn.adj 0 2))) fun h => by
      have := le_two h; exact absurd this (by decide)⟩

/-- The tip `0` with activity `false` (and its copy `1`). -/
def tipZeroPass : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 0) :=
  ⟨fun _ => false, fun b hin => by
    obtain ⟨b, hb⟩ := b
    rcases le_zero hb with rfl | rfl
    · exact absurd (show Input (G := tn) 0 by unfold Input; decide) hin.1
    · simp [f]⟩

/-- The two tips share no layer, so `(tipTwoPass, tipZeroPass)` is a compatible family. -/
lemma tips_disjoint {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 2)
    (h' : lpt (G := tn) b ≤ lpt (G := tn) 0) : False := by
  obtain rfl := le_two h
  rcases le_zero h' with h | h <;> exact absurd h (by decide)

/-- **The tang is not the limit of its tips.** The compatible family `(tipTwoPass, tipZeroPass)` of
the tips of `3` is not the restriction of any local forward pass at the tang: at the tang, the layer
`2 = 0 ∧ 1` is computed from the other tip, and `true ≠ false ∧ false`. -/
theorem tang_not_limit :
    ¬ ∃ s : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (tang conv_three),
        s.res two_le_tang = tipTwoPass ∧ s.res zero_le_tang = tipZeroPass := by
  rintro ⟨s, e₂, e₀⟩
  have v2 : s.1 ⟨2, two_le_tang⟩ = true :=
    congrArg (fun r : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 2) =>
      r.1 ⟨(2 : Fin 4), le_rfl⟩) e₂
  have v0 : s.1 ⟨0, zero_le_tang⟩ = false :=
    congrArg (fun r : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 0) =>
      r.1 ⟨(0 : Fin 4), le_rfl⟩) e₀
  have hin : Inner (G := tn) (tang conv_three) 2 := by
    refine ⟨fun hi => hi 0 (by decide), fun b' e => ?_⟩
    have k : ∀ b' : Fin 4, tn.adj b' 2 → b' = 0 ∨ b' = 1 := by decide
    rcases k b' e with rfl | rfl
    · exact zero_le_tang
    · exact (lpt_le_pred (G := tn) (by decide) (by decide : tn.adj 0 1)).trans zero_le_tang
  have := s.2 ⟨2, two_le_tang⟩ hin
  rw [v2] at this
  simp [f, v0] at this

end TipNet

end Γ
