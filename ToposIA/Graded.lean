/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Ring.Basic

/-!
# BB's Lemma 3.2, the negation step, with graded truth (Appendix A with `Ω = [0,1]`)

Belfiore–Bennequin's Lemma 3.2 (p. 52) says that the sets of theories excluding a proposition form a
presheaf. The key step of its proof is that pushing forward commutes with negation, `π★¬P = ¬π★P`.
In the model of Lemma 2.4 (`λ = f(−)`, `τ' = f⁻¹(−)` for the map `f : X' → X` from samples to
states) the step for a proposition `P'` reads "`λ¬P'` excludes `λP'`", and it holds exactly when no
state contains samples of both `P'` and `¬P'`. Here:

* **the crisp criterion** (`neg_step_iff`): the negation step holds for `P'` iff no state is
  **mixed**, iff `P'` is saturated (`f⁻¹(f P') = P'`);
* **the graded defect** `δ(P') = Σ_{x : f x mixed} w x` for a finite weighted sample, and the graded
  truth `1 − δ/μ ∈ [0,1]` of the negation step. Then: `δ = 0` iff the step holds (full support,
  `defect_eq_zero_iff`); `δ(¬P') = δ(P')` (`defect_compl`); `δ(P' ∪ Q') ≤ δ(P') + δ(Q')`
  (`defect_union_le`); and coarsening the states can only increase it (`defect_le_comp`): a
  data-processing inequality, so along a map of state spaces decidedness can only be lost. Injective
  state maps decide everything (`defect_injective`).

On a network, `ToposIA.Logic` applies this with `f = obs y`.
-/

open Finset

namespace Graded

variable {X' X Y : Type*} (f : X' → X)

/-- The states containing samples of `P'` and of `¬P'`. -/
def mixed (P' : Set X') : Set X := f '' P' ∩ f '' P'ᶜ

/-- **The negation step in the model, crisp form**: `λ¬P'` excludes `λP'` iff no state is mixed, iff
`P'` is saturated. -/
theorem neg_step_iff (P' : Set X') :
    (f '' P'ᶜ ⊆ (f '' P')ᶜ ↔ mixed f P' = ∅) ∧ (mixed f P' = ∅ ↔ f ⁻¹' (f '' P') = P') := by
  constructor
  · simp only [mixed, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.subset_def,
      Set.mem_compl_iff]
    exact ⟨fun h x ⟨h1, h2⟩ => h x h2 h1, fun h x h2 h1 => h x ⟨h1, h2⟩⟩
  · constructor
    · intro h
      refine Set.Subset.antisymm (fun x hx => ?_) (Set.subset_preimage_image f P')
      by_contra hn
      exact (Set.eq_empty_iff_forall_notMem.1 h) (f x) ⟨hx, x, hn, rfl⟩
    · intro h
      refine Set.eq_empty_iff_forall_notMem.2 fun s ⟨⟨a, ha, has⟩, ⟨b, hb, hbs⟩⟩ => hb ?_
      rw [← h]; exact ⟨a, ha, has.trans hbs.symm⟩

lemma mixed_compl (P' : Set X') : mixed f P'ᶜ = mixed f P' := by
  simp only [mixed, compl_compl, Set.inter_comm]

lemma mixed_union (P' Q' : Set X') : mixed f (P' ∪ Q') ⊆ mixed f P' ∪ mixed f Q' := by
  rintro s ⟨⟨a, ha | ha, rfl⟩, ⟨b, hb, hbs⟩⟩
  · exact Or.inl ⟨⟨a, ha, rfl⟩, ⟨b, fun h => hb (Or.inl h), hbs⟩⟩
  · exact Or.inr ⟨⟨a, ha, rfl⟩, ⟨b, fun h => hb (Or.inr h), hbs⟩⟩

/-- Coarsening (`g` after `f`) maps mixed states to mixed states. -/
lemma mixed_comp (g : X → Y) (P' : Set X') : g '' mixed f P' ⊆ mixed (g ∘ f) P' := by
  rintro _ ⟨s, ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbs⟩⟩, rfl⟩
  exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, by simp [hbs]⟩⟩

lemma mixed_injective (hf : Function.Injective f) (P' : Set X') : mixed f P' = ∅ :=
  ((neg_step_iff f P').2).2 (Set.preimage_image_eq P' hf)

/-! ## The graded defect -/

variable [Fintype X'] (w : X' → ℝ)

open scoped Classical in
/-- **The graded defect** of the negation step for `P'`: the mass of the samples lying in a mixed
state. -/
noncomputable def defect (P' : Set X') : ℝ := ∑ x ∈ univ.filter (fun x => f x ∈ mixed f P'), w x

/-- The total mass. -/
def mass : ℝ := ∑ x, w x

variable {w}

theorem defect_compl (P' : Set X') : defect f w P'ᶜ = defect f w P' := by
  classical
  unfold defect
  exact sum_congr (by ext x; simp [mixed_compl]) fun _ _ => rfl

theorem defect_nonneg (hw : ∀ x, 0 ≤ w x) (P' : Set X') : 0 ≤ defect f w P' :=
  sum_nonneg fun x _ => hw x

theorem defect_le_mass (hw : ∀ x, 0 ≤ w x) (P' : Set X') : defect f w P' ≤ mass w := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw x

theorem defect_union_le (hw : ∀ x, 0 ≤ w x) (P' Q' : Set X') :
    defect f w (P' ∪ Q') ≤ defect f w P' + defect f w Q' := by
  classical
  unfold defect
  calc ∑ x ∈ univ.filter (fun x => f x ∈ mixed f (P' ∪ Q')), w x
      ≤ ∑ x ∈ univ.filter (fun x => f x ∈ mixed f P') ∪
          univ.filter (fun x => f x ∈ mixed f Q'), w x := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hw x
        simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
        exact mixed_union f P' Q' hx
    _ ≤ _ := by
        have h := sum_union_inter (s₁ := univ.filter (fun x => f x ∈ mixed f P'))
          (s₂ := univ.filter (fun x => f x ∈ mixed f Q')) (f := w)
        have h0 : 0 ≤ ∑ x ∈ univ.filter (fun x => f x ∈ mixed f P') ∩
            univ.filter (fun x => f x ∈ mixed f Q'), w x := sum_nonneg fun x _ => hw x
        linarith

/-- **Data processing**: coarsening the states can only increase the defect. -/
theorem defect_le_comp (hw : ∀ x, 0 ≤ w x) (g : X → Y) (P' : Set X') :
    defect f w P' ≤ defect (g ∘ f) w P' := by
  classical
  unfold defect
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hw x
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact mixed_comp f g P' ⟨f x, hx, rfl⟩

/-- **The defect vanishes iff the negation step holds** (weights of full support). -/
theorem defect_eq_zero_iff (hw : ∀ x, 0 < w x) (P' : Set X') :
    defect f w P' = 0 ↔ f '' P'ᶜ ⊆ (f '' P')ᶜ := by
  classical
  rw [(neg_step_iff f P').1, defect, sum_eq_zero_iff_of_nonneg fun x _ => (hw x).le]
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.2 fun s hs => ?_
    obtain ⟨a, -, rfl⟩ := hs.1
    exact (hw a).ne' (h a (by simpa using hs))
  · intro h x hx
    simp only [mem_filter, h] at hx
    exact absurd hx.2 (Set.notMem_empty _)

theorem defect_injective (hf : Function.Injective f) (P' : Set X') : defect f w P' = 0 := by
  classical
  simp [defect, mixed_injective f hf]

/-- **The graded truth** of the negation step for `P'`, in `Ω = [0,1]`. -/
noncomputable def truth (P' : Set X') : ℝ := 1 - defect f w P' / mass w

/-- The graded truth lies in `[0,1]` (also for zero total mass, where it is `1`). -/
theorem truth_mem (hw : ∀ x, 0 ≤ w x) (P' : Set X') : truth f P' (w := w) ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := defect_nonneg f hw P'
  have h1 := defect_le_mass f hw P'
  exact ⟨sub_nonneg.2 (div_le_one_of_le₀ h1 (h0.trans h1)),
    sub_le_self _ (div_nonneg h0 (h0.trans h1))⟩

/-- Graded truth `1` is exactly the negation step (weights of full support). -/
theorem truth_eq_one_iff (hw : ∀ x, 0 < w x) (P' : Set X') :
    truth f P' (w := w) = 1 ↔ f '' P'ᶜ ⊆ (f '' P')ᶜ := by
  rw [← defect_eq_zero_iff f hw, truth, sub_eq_self, div_eq_zero_iff]
  refine ⟨fun h => h.elim id fun h0 => ?_, Or.inl⟩
  have hw' x := (hw x).le
  exact le_antisymm (h0 ▸ defect_le_mass f hw' P') (defect_nonneg f hw' P')

end Graded
