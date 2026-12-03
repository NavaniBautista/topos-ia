/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Shannon entropy: locally a coboundary; globally not, because coboundaries vanish

Vigneaux, *Information structures and their cohomology* (TAC 35, 2020), §1.3, in the **concrete
classical** case (his Ex. 2.1.1: observables are partitions of a finite set `Ω`) with **all** laws
on `Ω`.

* Observables are partitions `r : Setoid Ω`. The joint observable of `r` and `s` is the common
  refinement `r ⊓ s`, the certainty `⊤` is the trivial partition, and `X ≤ Y` means that `X` refines
  `Y`. So `S_X = {Y | X ≤ Y}`, and `X` is absorbing in `S_X` (`Y ⊓ X = X`).
* A law is `p : Ω → ℝ`, non-negative with total mass `1` (`IsLaw`).
* `Hs p r` is the entropy of the partition, and `act p r f = ∑_blocks P(block) f(P | block)` is
  averaged conditioning (`Entropy.avg`).

We compute the cohomology with the cochains of Vigneaux's eq. (15). (That they compute `Ext(ℝ_S,
F₁)` is Vigneaux, Props 3.2.1–3.2.2, not formalized here.) In degree 1 the cochain `f_X[Y] = H(Y)`
is a **cocycle** (`cocycle`, Shannon's chain rule). The two halves of the dichotomy are:

* **Locally trivial** (`local_coboundary`): for each fixed `X`, `H = δψ_X` on the monoid `S_X`, with
  `ψ_X = −H(X; ·)`. This is the contracting homotopy (3.37) with the absorbing element `X`, i.e.
  BB15's pattern `H = −δS`.
* **Globally, the easy half** (`coboundary_eq_zero`, `entropy_class_ne_zero`): a 0-cochain that is
  natural (`g_X = g_Y` along `X ≤ Y`) and local (`g_Y(P)` depends only on the law of `Y`) is
  constant on laws, because `⊤ ∈ S`. Its coboundary therefore vanishes, and `H`, which is not
  identically zero, is not a coboundary: `[H] ≠ 0` in `H¹`. The local primitives `ψ_X` cannot be
  glued, because the absorbing element `X` of `S_X` is not the absorbing element of `S_Y`.

What is **not** here: Vigneaux's computation that `H¹` is spanned by `H` (the characterization of
entropy by cohomology). With `⊤ ∈ S` every coboundary vanishes, so `[H] ≠ 0` only says `H ≠ 0`.
-/

open Finset Real

namespace VigneauxSite

variable {Ω : Type*} [Fintype Ω]

/-- A probability law on `Ω`. -/
structure IsLaw (p : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

/-- A law charges some sample, so there is one. -/
lemma IsLaw.nonempty {p : Ω → ℝ} (hp : IsLaw p) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using hp.sum_one

open scoped Classical in
/-- Entropy of a partition. -/
noncomputable def Hs (p : Ω → ℝ) (r : Setoid Ω) : ℝ := Entropy.H p (Quotient.mk r)

open scoped Classical in
/-- Averaged conditioning by a partition. -/
noncomputable def act (p : Ω → ℝ) (r : Setoid Ω) (f : (Ω → ℝ) → ℝ) : ℝ :=
  Entropy.avg p (Quotient.mk r) f

/-! ## Entropy depends only on the partition -/

section Kernel

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Pointwise form: `H(X; P) = −∑_ω P(ω) log P(X = X ω)`. -/
lemma H_eq_sum (p : Ω → ℝ) (X : Ω → α) :
    Entropy.H p X = ∑ ω, -(p ω * log (Entropy.mass p X (X ω))) := by
  unfold Entropy.H
  rw [← Finset.sum_fiberwise univ X (fun ω => -(p ω * log (Entropy.mass p X (X ω))))]
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ ω with X ω = x, -(p ω * log (Entropy.mass p X (X ω))))
      = ∑ ω with X ω = x, -(p ω * log (Entropy.mass p X x)) from
      sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]]
  simp only [negMulLog, Entropy.mass, ← sum_neg_distrib]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype α] in
lemma mass_congr_ker {β : Type*} [DecidableEq β] (p : Ω → ℝ) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) (ω : Ω) :
    Entropy.mass p X (X ω) = Entropy.mass p Y (Y ω) := by
  unfold Entropy.mass
  exact sum_congr (by ext ω'; simp [h ω ω']) fun _ _ => rfl

/-- Two observables with the same partition have the same entropy. -/
lemma H_congr_ker {β : Type*} [Fintype β] [DecidableEq β] (p : Ω → ℝ) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : Entropy.H p X = Entropy.H p Y := by
  rw [H_eq_sum, H_eq_sum]
  exact sum_congr rfl fun ω _ => by rw [mass_congr_ker p h ω]

end Kernel

open scoped Classical in
/-- The joint observable of two partitions is their common refinement. -/
lemma Hs_inf (p : Ω → ℝ) (r s : Setoid Ω) :
    Hs p (r ⊓ s) = Entropy.H p (Entropy.pair (Quotient.mk r) (Quotient.mk s)) := by
  unfold Hs
  refine H_congr_ker p fun ω ω' => ?_
  simp only [Entropy.pair, Prod.mk.injEq, Quotient.eq]
  rfl

/-! ## The cocycle and the local coboundary -/

open scoped Classical in
/-- **Shannon's chain rule for partitions**: `H(r ⊓ s) = H(r) + r.H(s)`. With `f_X[Y] = H(Y)` this
is the 1-cocycle equation (17) of Vigneaux, at every object `X` and every `Y, Z ∈ S_X`. -/
theorem cocycle {p : Ω → ℝ} (hp : IsLaw p) (r s : Setoid Ω) :
    Hs p (r ⊓ s) = Hs p r + act p r (fun q => Hs q s) := by
  rw [Hs_inf, Entropy.chain_rule hp.nonneg]; rfl

/-- **Locally a coboundary** (BB15's `H = −δS` pattern; the contraction (3.37) with the absorbing
element `X`). On the monoid `S_X`, `H(Y) = Y.ψ_X − ψ_X` with `ψ_X = −H(X; ·)`, for every `Y ≥ X`. -/
theorem local_coboundary {p : Ω → ℝ} (hp : IsLaw p) {X Y : Setoid Ω} (hXY : X ≤ Y) :
    Hs p Y = act p Y (fun q => -Hs q X) - (-Hs p X) := by
  have h := cocycle hp Y X
  rw [inf_eq_right.2 hXY] at h
  have : act p Y (fun q => -Hs q X) = -act p Y (fun q => Hs q X) := by
    simp [act, Entropy.avg, mul_neg, sum_neg_distrib]
  rw [this]; linarith

/-! ## Globally not a coboundary -/

open scoped Classical in
/-- Conditioning a law on an event of positive mass gives a law. -/
lemma isLaw_cond {p : Ω → ℝ} (hp : IsLaw p) (r : Setoid Ω) (c : Quotient r)
    (hc : Entropy.mass p (Quotient.mk r) c ≠ 0) : IsLaw (Entropy.cond p (Quotient.mk r) c) := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold Entropy.cond
    split_ifs
    · exact div_nonneg (hp.nonneg ω) (Entropy.mass_nonneg hp.nonneg _ _)
    · exact le_rfl
  · have := Entropy.sum_mass_cond (p := p) (Quotient.mk r) (fun ω : Ω => ω) hc
    rwa [Entropy.sum_mass] at this

open scoped Classical in
/-- Averaging a function that is constant on laws returns that constant. -/
lemma act_const {p : Ω → ℝ} (hp : IsLaw p) (r : Setoid Ω) {g : (Ω → ℝ) → ℝ} {c : ℝ}
    (hg : ∀ q, IsLaw q → g q = c) : act p r g = c := by
  unfold act Entropy.avg
  rw [show (∑ x, Entropy.mass p (Quotient.mk r) x * g (Entropy.cond p (Quotient.mk r) x))
      = ∑ x, Entropy.mass p (Quotient.mk r) x * c from sum_congr rfl fun x _ => by
        by_cases h : Entropy.mass p (Quotient.mk r) x = 0
        · simp [h]
        · rw [hg _ (isLaw_cond hp r x h)]]
  rw [← sum_mul, Entropy.sum_mass, hp.sum_one, one_mul]

open scoped Classical in
/-- A **0-cochain** of the structure `S`: a value `g X P` for each observable `X ∈ S` and law `P`,
which is **natural** (`g_X = g_Y` along each arrow `X → Y` of `S`, i.e. `X ≤ Y`) and **local**
(`g_Y(P)` depends only on the law of `Y`). -/
structure Cochain0 (S : Set (Setoid Ω)) (g : Setoid Ω → (Ω → ℝ) → ℝ) : Prop where
  natural : ∀ X ∈ S, ∀ Y ∈ S, X ≤ Y → ∀ q, IsLaw q → g X q = g Y q
  local' : ∀ Y ∈ S, ∀ q q', IsLaw q → IsLaw q' →
    (∀ c, Entropy.mass q (Quotient.mk Y) c = Entropy.mass q' (Quotient.mk Y) c) → g Y q = g Y q'

open scoped Classical in
/-- On the certainty `⊤` every law has the same image (total mass `1`). -/
lemma mass_top {q : Ω → ℝ} (hq : IsLaw q) (c : Quotient (⊤ : Setoid Ω)) :
    Entropy.mass q (Quotient.mk ⊤) c = 1 := by
  unfold Entropy.mass
  rw [show (univ.filter fun ω => Quotient.mk (⊤ : Setoid Ω) ω = c) = univ from by
    ext ω; simp only [mem_filter, mem_univ, true_and, iff_true]
    induction c using Quotient.inductionOn with
    | h a => exact Quotient.sound trivial]
  exact hq.sum_one

/-- A natural, local 0-cochain is constant on laws, because the structure contains `⊤`. -/
lemma cochain0_const {S : Set (Setoid Ω)} (htop : ⊤ ∈ S) {g : Setoid Ω → (Ω → ℝ) → ℝ}
    (hg : Cochain0 S g) {p₀ : Ω → ℝ} (h₀ : IsLaw p₀) {X : Setoid Ω} (hX : X ∈ S) :
    ∀ q, IsLaw q → g X q = g ⊤ p₀ := fun q hq => by
  rw [hg.natural X hX ⊤ htop le_top q hq]
  exact hg.local' ⊤ htop q p₀ hq h₀ fun c => by rw [mass_top hq, mass_top h₀]

/-- **Every 1-coboundary vanishes**: `(δg)_X[Y] = Y.g_X − g_X = 0` for a natural, local `g`. -/
theorem coboundary_eq_zero {S : Set (Setoid Ω)} (htop : ⊤ ∈ S) {g : Setoid Ω → (Ω → ℝ) → ℝ}
    (hg : Cochain0 S g) {X : Setoid Ω} (hX : X ∈ S) (Y : Setoid Ω) {p : Ω → ℝ} (hp : IsLaw p) :
    act p Y (g X) - g X p = 0 := by
  rw [act_const hp Y (cochain0_const htop hg hp hX), cochain0_const htop hg hp hX p hp, sub_self]

/-- **Shannon entropy is not a coboundary (the easy half).** If some observable `Y ∈ S` has non-zero
entropy for some law, then the cocycle `f_X[Y] = H(Y)` is not the coboundary of any natural, local
0-cochain: `[H] ≠ 0` in `H¹(S, F₁)`. Contrast with `local_coboundary` (trivial on each `S_X`). This
is the easy half of Vigneaux's computation of `H¹`; that `H¹` is spanned by `H` is not proved. -/
theorem entropy_class_ne_zero {S : Set (Setoid Ω)} (htop : ⊤ ∈ S) {Y : Setoid Ω} (hY : Y ∈ S)
    {p : Ω → ℝ} (hp : IsLaw p) (hH : Hs p Y ≠ 0) :
    ¬ ∃ g, Cochain0 S g ∧
      ∀ X ∈ S, ∀ Z ∈ S, X ≤ Z → ∀ q, IsLaw q → Hs q Z = act q Z (g X) - g X q := by
  rintro ⟨g, hg, hδ⟩
  exact hH (by rw [hδ Y hY Y hY le_rfl p hp, coboundary_eq_zero htop hg hY Y hp])

open scoped Classical in
/-- An observable with two blocks of positive mass has positive entropy, so the theorem applies to
any structure with a non-trivial observable (e.g. a fair coin). -/
example : Hs (fun _ : Bool => (1 / 2 : ℝ)) (Setoid.ker id) ≠ 0 := by
  rw [Hs, H_eq_sum]
  have hm : ∀ b : Bool, Entropy.mass (fun _ : Bool => (1 / 2 : ℝ)) (Quotient.mk (Setoid.ker id))
      (Quotient.mk (Setoid.ker id) b) = 1 / 2 := by
    intro b
    unfold Entropy.mass
    rw [show (univ.filter fun ω : Bool =>
        Quotient.mk (Setoid.ker id) ω = Quotient.mk (Setoid.ker id) b) = {b} by
      ext ω; simp [Quotient.eq, Setoid.ker_def]]
    simp
  simp only [hm, Fintype.sum_bool]
  have : log (1 / 2 : ℝ) ≠ 0 := by
    rw [one_div, log_inv]; exact neg_ne_zero.2 (log_ne_zero_of_pos_of_ne_one two_pos (by norm_num))
  intro h; apply this; linarith

end VigneauxSite
