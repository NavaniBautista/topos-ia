/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Data
import ToposIA.Graded
import ToposIA.DoubleNeg
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Tactic.Linarith

/-!
# The logic of a network on data

A proposition about the data is a set of samples `P : Set Ω`. A point `y` of the site **decides**
`P` when no state of `y` contains samples of `P` and of its negation (`Decided`). In probabilistic
terms, `P` is **measurable** for the partition of the samples into states of `y`
(`decided_iff_saturated`); "decide" has nothing to do with computability here. It is also the
negation step `π★¬P = ¬π★P` of the proof of Belfiore–Bennequin's Lemma 3.2, read in the network: the
image of `¬P` excludes the image of `P` (`decided_iff_neg_step`).

Main results.

* `decided_iff_saturated`, `decided_iff_neg_step`: three equivalent readings of "the layer knows
  `P`";
* `decided_mono`: decided propositions propagate **up** the site: if `x ≤ y` decides `P`, so does
  `y`;
* `undecided`: the points that do not decide `P` form an open of `X` (a global truth value of
  `Sh(X)`, informally);
* `decided_of_coarsening`: states obtained by clustering what a point sees can only decide less;
* `decidedAlgebra`, `decidedAlgebra_mono`: at each point the decided propositions form a Boolean
  subalgebra of `𝒫(Ω)` (the truth of a layer is classical on what it decides), and it grows up the
  site. This monotone family of Boolean algebras, equivalently of partitions, is the object the rest
  of the library reads;
* `decided_iff_preimage`: deciding is measurability, `P` is a function of what `y` sees;
* `defect_antitone`, `truth_monotone`: the graded truth `1 − δ/μ` of the negation step can only grow
  up the site;
* `classicalShadow`: the truth values of the topos `Sh(X)` (lower sets) are intuitionistic; their
  regular part is the Boolean algebra of subsets of the minimal points, which are the outputs and
  the tips (Thm 1.2). They fail excluded middle as soon as `X` has two comparable points
  (`DoubleNeg.notMem_sup_compl_Iic`), whatever the data.
-/

open CategoryTheory Opposite

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} (ε : Ω → ∀ b, Input b → E b)

/-- **The point `y` of the site decides the proposition `P`**: no state of `y` mixes `P` and `¬P`.
-/
def Decided (y : X G) (P : Set Ω) : Prop := Graded.mixed (obs f w ε y) P = ∅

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

/-- `y` decides `P` iff `P` is a union of states of `y` (a function of what `y` sees). -/
theorem decided_iff_saturated (y : X G) (P : Set Ω) :
    Decided f w ε y P ↔ obs f w ε y ⁻¹' (obs f w ε y '' P) = P :=
  (Graded.neg_step_iff _ P).2

/-- **The negation step of BB's Lemma 3.2, in the network**: `y` decides `P` iff the image of `¬P`
excludes the image of `P`. -/
theorem decided_iff_neg_step (y : X G) (P : Set Ω) :
    Decided f w ε y P ↔ obs f w ε y '' Pᶜ ⊆ (obs f w ε y '' P)ᶜ :=
  (Graded.neg_step_iff _ P).1.symm

/-- **Decided propositions propagate up the site.** -/
theorem decided_mono {x y : X G} (h : x ≤ y) {P : Set Ω} (hx : Decided f w ε x P) :
    Decided f w ε y P := by
  have hsub := Graded.mixed_comp (obs f w ε y) (Loc.res h) P
  rw [← obs_comp f w ε h] at hsub
  unfold Decided at hx ⊢
  rw [hx] at hsub
  exact Set.image_eq_empty.1 (Set.subset_empty_iff.1 hsub)

theorem decided_compl {y : X G} {P : Set Ω} (h : Decided f w ε y P) : Decided f w ε y Pᶜ := by
  unfold Decided at h ⊢; rwa [Graded.mixed_compl]

theorem decided_union {y : X G} {P Q : Set Ω} (hP : Decided f w ε y P) (hQ : Decided f w ε y Q) :
    Decided f w ε y (P ∪ Q) := by
  unfold Decided at hP hQ ⊢
  exact Set.subset_empty_iff.1 ((Graded.mixed_union _ P Q).trans (by rw [hP, hQ, Set.union_empty]))

theorem decided_inter {y : X G} {P Q : Set Ω} (hP : Decided f w ε y P) (hQ : Decided f w ε y Q) :
    Decided f w ε y (P ∩ Q) := by
  have :=
      decided_compl f w ε (decided_union f w ε (decided_compl f w ε hP) (decided_compl f w ε hQ))
  rwa [← Set.compl_inter, compl_compl] at this

theorem decided_univ (y : X G) : Decided f w ε y (Set.univ : Set Ω) := by
  unfold Decided Graded.mixed; simp

theorem decided_empty (y : X G) : Decided f w ε y (∅ : Set Ω) := by
  unfold Decided Graded.mixed; simp

/-- **Measurability**: `y` decides `P` iff `P` is the preimage of a set of states of `y`, i.e. a
function of what `y` sees. -/
theorem decided_iff_preimage (y : X G) (P : Set Ω) :
    Decided f w ε y P ↔ ∃ S, P = obs f w ε y ⁻¹' S := by
  rw [decided_iff_saturated]
  refine ⟨fun h => ⟨_, h.symm⟩, ?_⟩
  rintro ⟨S, rfl⟩
  exact Set.preimage_image_preimage

/-- **What a point decides is a Boolean algebra**: the propositions decided at `y` form a Boolean
subalgebra of `𝒫(Ω)`, the sets measurable for the partition of `Ω` into states of `y`
(`decided_iff_preimage`). -/
def decidedAlgebra (y : X G) : BooleanSubalgebra (Set Ω) where
  carrier := {P | Decided f w ε y P}
  supClosed' _ hP _ hQ := decided_union f w ε hP hQ
  infClosed' _ hP _ hQ := decided_inter f w ε hP hQ
  compl_mem' hP := decided_compl f w ε hP
  bot_mem' := decided_empty f w ε y

theorem mem_decidedAlgebra {y : X G} {P : Set Ω} :
    P ∈ decidedAlgebra f w ε y ↔ Decided f w ε y P :=
  Iff.rfl

/-- **Going up the site, a point decides more**: `y ↦ decidedAlgebra y` is monotone, a functor from
`X` to Boolean algebras and inclusions. Dually, the partitions into states get finer going up
(`states_mono`). -/
theorem decidedAlgebra_mono : Monotone (decidedAlgebra f w ε) :=
  fun _ _ h _ hP => decided_mono f w ε h hP

/-- **Clustering is safe for decisions.** If the states used in practice (for example k-means
clusters of the activities) are a function `g` of what `y` sees, every proposition they decide is
decided by `y`. -/
theorem decided_of_coarsening {y : X G} {S : Type*} (g : Loc f w y → S) {P : Set Ω}
    (h : Graded.mixed (g ∘ obs f w ε y) P = ∅) : Decided f w ε y P := by
  have hsub := Graded.mixed_comp (obs f w ε y) g P
  rw [h] at hsub
  exact Set.image_eq_empty.1 (Set.subset_empty_iff.1 hsub)

/-- **Undecidedness is an open of the network.** The points of the site that do not decide `P` form
a lower set of `X`, i.e. an open of the Alexandrov space of the network. By standard topos theory
the opens are the global truth values of `Sh(X)` (subobjects of the terminal gavilla); that
identification is **not** formalized here. -/
def undecided (P : Set Ω) : LowerSet (X G) where
  carrier := {y | ¬ Decided f w ε y P}
  lower' := fun _ _ hba ha hb => ha (decided_mono f w ε hba hb)

theorem mem_undecided {P : Set Ω} {y : X G} : y ∈ undecided f w ε P ↔ ¬ Decided f w ε y P := Iff.rfl

/-! ## Graded truth along the site -/

section Graded

variable [Fintype Ω] (μ : Ω → ℝ)

/-- **The defect of the negation step can only decrease up the site.** -/
theorem defect_antitone (hμ : ∀ ω, 0 ≤ μ ω) {x y : X G} (h : x ≤ y) (P : Set Ω) :
    Graded.defect (obs f w ε y) μ P ≤ Graded.defect (obs f w ε x) μ P := by
  rw [obs_comp f w ε h]
  exact Graded.defect_le_comp _ hμ (Loc.res h) P

/-- **The graded truth of the negation step can only increase up the site.** -/
theorem truth_monotone (hμ : ∀ ω, 0 ≤ μ ω) {x y : X G} (h : x ≤ y) (P : Set Ω) :
    Graded.truth (obs f w ε x) (w := μ) P ≤ Graded.truth (obs f w ε y) (w := μ) P := by
  unfold Graded.truth
  have := div_le_div_of_nonneg_right (c := Graded.mass μ) (defect_antitone f w ε μ hμ h P)
    (Finset.sum_nonneg fun ω _ => hμ ω)
  linarith

/-- With positive weights, graded truth `1` at `y` is exactly "`y` decides `P`". -/
theorem truth_eq_one_iff (hμ : ∀ ω, 0 < μ ω) (y : X G) (P : Set Ω) :
    Graded.truth (obs f w ε y) (w := μ) P = 1 ↔ Decided f w ε y P := by
  rw [Graded.truth_eq_one_iff _ hμ, decided_iff_neg_step]

end Graded

/-! ## The classical shadow of the topos `Sh(X)` -/

/-- **The classical shadow of the network's logic.** The regular truth values of `Sh(X)` (lower sets
`U` with `¬¬U = U`) are exactly the subsets of the minimal points of the site. -/
noncomputable def classicalShadow : {U : LowerSet (X G) // Uᶜᶜ = U} ≃o Set {m : X G // IsMin m} :=
  DoubleNeg.regularEquiv

/-- … and the minimal points are output layers or tips (Thm 1.2), where the network's logic becomes
Boolean. -/
theorem minimal_points {m : X G} (hm : IsMin m) : ∃ a,
    m.1 = .orig a ∧ (Output a ∨ Tip a) := isMin_cases hm

end Γ
