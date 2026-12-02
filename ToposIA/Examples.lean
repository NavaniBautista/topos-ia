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

For `P = "d = true"`:
* `decided_data`: the data layer decides `P`;
* `not_decided_xor`: the layer `2 = d xor n` does **not** decide `P` (one-time pad);
* `decided_tang`: the tang of `2`, which glues the two tips (`ToposIA.Gluing`), decides `P` again.

In numbers (`information_lost_and_recovered`, uniform law): `I(data layer ; d) = log 2`, `I(d xor n
; d) = 0`, `I(tang ; d) = log 2`.

And for `Q = "d xor n"` (`synergy`): neither branch (data, noise) decides `Q`, the tang that glues
them does.

`excluded_middle_fails`: for `U = "P is undecided"`, `U ∨ ¬U` is false at the tang, so the internal
logic is not Boolean on these data. `TipNet.tang_not_limit` (below) shows that the tang is not the
limit of its tips.

So along the network the same proposition is decided, lost, and recovered by gluing. This is what
the topos is about: the convergent layer alone has lost `P`, its tang has not.
-/

open CategoryTheory

namespace Γ

namespace XorNet

/-- Edges: `0 → 2`, `1 → 2`, `0 → 3`. -/
def adj (x y : Fin 4) : Prop := (x.val, y.val) ∈ [(0, 2), (1, 2), (0, 3)]

instance : DecidableRel adj := by unfold adj; infer_instance

/-- The network. -/
abbrev xn : Γ where
  V := Fin 4
  adj := adj
  no_loop := by unfold adj; decide
  directed a b h₁ h₂ := by
    have key : ∀ x y, adj x y → x < y := by unfold adj; decide
    have mono : ∀ {a b}, Relation.ReflTransGen adj a b → a ≤ b := fun h => by
      induction h with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans (key _ _ e).le
    exact le_antisymm (mono h₁) (mono h₂)

lemma c2 : Conv (G := xn) 2 := by decide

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
lemma le_two {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 2) : b = 2 := by
  obtain ⟨c, hc, p⟩ := reach_orig (show R (G := xn) (.orig 2) (.orig b) from h)
  cases hc
  rcases p.cases_head with h' | ⟨d, e, -⟩
  · exact h'.symm
  · exact absurd e (by revert d; unfold xn adj; decide)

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

theorem decided_tang : Decided (G := xn) f (fun _ => ()) ε (tang c2) P := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 0 (tip_le_tang c2 (by decide))
  rw [run_0 ω, run_0 ω'] at this
  exact hω' (show ω'.1 = true by rw [← this]; exact hω)

/-- **Decided, lost, recovered by gluing.** -/
theorem nonvacuous :
    Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) P ∧
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2) P ∧
    Decided (G := xn) f (fun _ => ()) ε (tang c2) P :=
  ⟨decided_data, not_decided_xor, decided_tang⟩

/-- In particular the layer `2` lies in the open "undecided", a non-trivial truth value of the
topos. -/
theorem undecided_nontrivial :
    lpt (G := xn) 2 ∈ undecided (G := xn) f (fun _ => ()) ε P ∧
      tang c2 ∉ undecided (G := xn) f (fun _ => ()) ε P :=
  ⟨not_decided_xor, fun h => h decided_tang⟩

/-- **The logic of the topos is not Boolean on these data.** For the truth value `U = "P is
undecided"`, the excluded middle `U ∨ ¬U` fails at the tang of `2`: the tang decides `P` (so `U` is
false there), but a point below it (the layer `d xor n`) does not (so `¬U` is false there too). -/
theorem excluded_middle_fails :
    tang c2 ∉ undecided (G := xn) f (fun _ => ()) ε P ⊔
      (undecided (G := xn) f (fun _ => ()) ε P)ᶜ := by
  rintro (h | h)
  · exact h decided_tang
  · exact (DoubleNeg.mem_compl_iff _ _).1 h (lpt (G := xn) 2) (pt_le_tang c2) not_decided_xor

theorem excluded_middle_ne_top :
    undecided (G := xn) f (fun _ => ()) ε P ⊔ (undecided (G := xn) f (fun _ => ()) ε P)ᶜ ≠ ⊤ :=
  fun h => excluded_middle_fails (h ▸ LowerSet.mem_top)

/-! ## Numbers: information lost and recovered -/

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
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (tang c2)) (labelOf P) = log 2 := by
  rw [mutualInfo_of_decided _ _ _ isLaw_unif decided_data,
      mutualInfo_of_decided _ _ _ isLaw_unif decided_tang,
    entropy_P]
  exact ⟨rfl, rfl⟩

/-- **In numbers: `log 2` bits of the data, then `0`, then `log 2` again after gluing.** -/
theorem information_lost_and_recovered :
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0)) (labelOf P) = log 2 ∧
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2)) (labelOf P) = 0 ∧
    mutualInfo unif (states (G := xn) f (fun _ => ()) ε (tang c2)) (labelOf P) = log 2 ∧
    0 < log (2 : ℝ) :=
  ⟨mutualInfo_data_tang.1, mutualInfo_xor, mutualInfo_data_tang.2, log_pos one_lt_two⟩

end Numbers

/-! ## Synergy: a label that only the gluing knows -/

/-- `Q = "d xor n = true"`. -/
def Q : Set (Bool × Bool) := {ω | xor ω.1 ω.2 = true}

lemma sink {c : Fin 4} (hc : ∀ d, ¬ xn.adj c d) {u : Fork xn} (h : R (.orig c) u) :
    u = .orig c := by
  rcases h.cases_head with h' | ⟨v, e, -⟩
  · exact h'.symm
  · cases v <;> simp only [E] at e
    exact absurd e.1 (hc _)

/-- Below the noise layer `1` there is only `1` (its edge into the convergent `2` is replaced by the
fork). -/
lemma le_one {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 1) : b = 1 := by
  rcases (show R (G := xn) (.orig 1) (.orig b) from h).cases_head with h' | ⟨v, e, -⟩
  · cases h'; rfl
  · cases v with
    | orig c =>
      have : xn.adj 1 c ∧ ¬ Conv (G := xn) c := by simpa [Γ.E] using e
      have key : ∀ c : Fin 4, ¬ (xn.adj 1 c ∧ ¬ Conv (G := xn) c) := by unfold Conv; decide
      exact absurd this (key c)
    | _ => simp [Γ.E] at e

/-- Below the data layer `0` there are only `0` and its copy `3`. -/
lemma le_zero {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 0) : b = 0 ∨ b = 3 := by
  rcases (show R (G := xn) (.orig 0) (.orig b) from h).cases_head with h' | ⟨v, e, p⟩
  · cases h'; exact .inl rfl
  · cases v with
    | orig c =>
      have : xn.adj 0 c ∧ ¬ Conv (G := xn) c := by simpa [Γ.E] using e
      have key : ∀ c : Fin 4, xn.adj 0 c ∧ ¬ Conv (G := xn) c → c = 3 := by unfold Conv; decide
      have hc : c = 3 := key c this
      subst hc
      have := sink (by decide) p
      cases this; exact .inr rfl
    | _ => simp [Γ.E] at e

lemma run_3 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 3 = ω.1 := by
  rw [run_globalEq (G := xn) f (fun _ => ()) ε ω 3 (by decide)]
  simp only [f]
  rw [← run_0 ω]
  rfl

/-- **Synergy at a merge.** Neither branch decides `d xor n`, the tang that glues them does. -/
theorem synergy :
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) Q ∧
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 1) Q ∧
    Decided (G := xn) f (fun _ => ()) ε (tang c2) Q := by
  refine ⟨?_, ?_, ?_⟩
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
  · rw [decided_iff_separates]
    intro ω ω' hω hω' e
    have h0 := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 0 (tip_le_tang c2 (by decide))
    have h1 := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 1 (tip_le_tang c2 (by decide))
    rw [run_0, run_0] at h0
    rw [run_1, run_1] at h1
    exact hω' (show xor ω'.1 ω'.2 = true by rw [← h0, ← h1]; exact hω)

end XorNet

end Γ

namespace Γ

/-! ## The tang is not the limit of its tips -/

namespace TipNet

/-- Edges: `0 → 1`, `0 → 2`, `1 → 2`, `2 → 3`, `0 → 3`. Layer `2` is convergent (from `0, 1`) and is
itself a tip of the convergent layer `3` (from `0, 2`). -/
def adj (x y : Fin 4) : Prop := (x.val, y.val) ∈ [(0, 1), (0, 2), (1, 2), (2, 3), (0, 3)]

instance : DecidableRel adj := by unfold adj; infer_instance

/-- The network `tn`. -/
abbrev tn : Γ where
  V := Fin 4
  adj := adj
  no_loop := by unfold adj; decide
  directed a b h₁ h₂ := by
    have key : ∀ x y, adj x y → x < y := by unfold adj; decide
    have mono : ∀ {a b}, Relation.ReflTransGen adj a b → a ≤ b := fun h => by
      induction h with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans (key _ _ e).le
    exact le_antisymm (mono h₁) (mono h₂)

lemma c3 : Conv (G := tn) 3 := by decide

/-- `1 = copy of 0`, `2 = 0 ∧ 1`, the rest constant. -/
def f (b : Fin 4) (_ : Unit) (ins : {b' // tn.adj b' b} → Bool) : Bool :=
  if h : b = 1 then ins ⟨0, h ▸ by decide⟩
  else if h2 : b = 2 then ins ⟨0, h2 ▸ by decide⟩ && ins ⟨1, h2 ▸ by decide⟩ else false

lemma sink {c : Fin 4} (hc : ∀ d, ¬ (tn.adj c d ∧ ¬ Conv (G := tn) d)) {u : Fork tn}
    (h : R (.orig c) u) : u = .orig c := by
  rcases h.cases_head with h' | ⟨v, e, -⟩
  · exact h'.symm
  · cases v with
    | orig d => exact absurd (by simpa [Γ.E] using e) (hc d)
    | _ => simp [Γ.E] at e

lemma le_two {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 2) : b = 2 := by
  have key : ∀ d : Fin 4, ¬ (tn.adj 2 d ∧ ¬ Conv (G := tn) d) := by unfold Conv; decide
  have := sink key (show R (G := tn) (.orig 2) (.orig b) from h)
  cases this; rfl

lemma le_zero {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 0) : b = 0 ∨ b = 1 := by
  rcases (show R (G := tn) (.orig 0) (.orig b) from h).cases_head with h' | ⟨v, e, p⟩
  · cases h'; exact .inl rfl
  · cases v with
    | orig c =>
      have e' : tn.adj 0 c ∧ ¬ Conv (G := tn) c := by simpa [Γ.E] using e
      have k1 : ∀ c : Fin 4, tn.adj 0 c ∧ ¬ Conv (G := tn) c → c = 1 := by unfold Conv; decide
      obtain rfl := k1 c e'
      have k2 : ∀ d : Fin 4, ¬ (tn.adj 1 d ∧ ¬ Conv (G := tn) d) := by unfold Conv; decide
      have := sink k2 p
      cases this; exact .inr rfl
    | _ => simp [Γ.E] at e

lemma h₂ : lpt (G := tn) 2 ≤ tang c3 := tip_le_tang c3 (by decide)
lemma h₀ : lpt (G := tn) 0 ≤ tang c3 := tip_le_tang c3 (by decide)

/-- The tip `2` with activity `true`. -/
def s₂ : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 2) :=
  ⟨fun _ => true, fun b hin => by
    obtain ⟨b, hb⟩ := b
    obtain rfl := le_two hb
    exact absurd (hin.2 0 (by exact (by decide : tn.adj 0 2))) fun h => by
      have := le_two h; exact absurd this (by decide)⟩

/-- The tip `0` with activity `false` (and its copy `1`). -/
def s₀ : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 0) :=
  ⟨fun _ => false, fun b hin => by
    obtain ⟨b, hb⟩ := b
    rcases le_zero hb with rfl | rfl
    · exact absurd (show Input (G := tn) 0 by unfold Input; decide) hin.1
    · simp [f]⟩

/-- The two tips share no layer, so `(s₂, s₀)` is a compatible family. -/
lemma tips_disjoint {b : Fin 4} (h : lpt (G := tn) b ≤ lpt (G := tn) 2)
    (h' : lpt (G := tn) b ≤ lpt (G := tn) 0) : False := by
  obtain rfl := le_two h
  rcases le_zero h' with h | h <;> exact absurd h (by decide)

/-- **The tang is not the limit of its tips.** The compatible family `(s₂, s₀)` of the tips of `3`
is not the restriction of any local forward pass at the tang: at the tang, layer `2 = 0 ∧ 1` is
computed from the other tip, and `true ≠ false ∧ false`. -/
theorem tang_not_limit :
    ¬ ∃ s : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (tang c3),
        s.res h₂ = s₂ ∧ s.res h₀ = s₀ := by
  rintro ⟨s, e₂, e₀⟩
  have v2 : s.1 ⟨2, h₂⟩ = true :=
    congrArg (fun r : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 2) =>
      r.1 ⟨(2 : Fin 4), le_rfl⟩) e₂
  have v0 : s.1 ⟨0, h₀⟩ = false :=
    congrArg (fun r : Loc (G := tn) (E := fun _ => Bool) f (fun _ => ()) (lpt 0) =>
      r.1 ⟨(0 : Fin 4), le_rfl⟩) e₀
  have hin : Inner (G := tn) (tang c3) 2 := by
    refine ⟨fun hi => hi 0 (by decide), fun b' e => ?_⟩
    have k : ∀ b' : Fin 4, tn.adj b' 2 → b' = 0 ∨ b' = 1 := by decide
    rcases k b' e with rfl | rfl
    · exact h₀
    · exact (pt_le_pred (G := tn) (by decide) (by decide : tn.adj 0 1)).trans h₀
  have := s.2 ⟨2, h₂⟩ hin
  rw [v2] at this
  simp [f, v0] at this

end TipNet

end Γ
