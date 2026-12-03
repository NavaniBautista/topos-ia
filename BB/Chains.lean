/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin, Appendix D: non-Boolean information functions on chains

The site is the chain `Sₙ = 0 → 1 → ⋯ → n`. `E` is a presheaf on it with injective maps
`Eᵢ → Eᵢ₋₁`, modelled as a decreasing chain of finite sets `Eₙ ⊆ ⋯ ⊆ E₀`. A subobject
(a "proposition") is a decreasing chain `Tₙ ⊆ ⋯ ⊆ T₀` with `Tₖ ⊆ Eₖ`.

* **Lemma D.1** (`lemma_D1`): the Heyting implication of the topos is
  `(Q ⇒ T)ₖ = ⋂_{j ≤ k} (Tⱼ ∪ (Eⱼ \ Qⱼ))`, i.e. `Uₖ = Uₖ₋₁ ∧ (Tₖ ∨ (Eₖ \ Qₖ))` (`imp_succ`).
  Formally: `imp` is a subobject, and `V ∧ Q ≤ T ↔ V ≤ (Q ⇒ T)`.
* **Lemma D.2** (`lemma_D2`): `ψ_δ(T) = Σₖ δₖ μ(Tₖ)` is strictly increasing.
* **Erratum, Prop D.1** (`propD1_false`): "under the hypothesis `δₖ > δₖ₊₁ + ⋯ + δₙ`, `ψ_δ` is
  concave, i.e. `ψ(Q⇒T) − ψ(T) − ψ(Q⇒T') + ψ(T') ≥ 0` for `T ≤ T'`". It is false. Take `n = 1` and
  one point `x`, with `T = (∅, ∅)`, `T' = Q = ({x}, ∅)`. Then `Q⇒T = ⊥`, `Q⇒T' = ⊤`, and the
  expression is `-δ₁ < 0`, for every admissible `δ`. The proof in the paper only counts the points
  of `T'₀ \ T₀` outside `Q₀`.
-/

namespace Chains

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- A subobject of `E`: a decreasing chain below `E`. -/
def IsSub (E T : Fin (n + 1) → Finset α) : Prop := Antitone T ∧ ∀ k, T k ⊆ E k

/-- Lemma D.1: `(Q ⇒ T)ₖ = ⋂_{j ≤ k} (Tⱼ ∪ (Eⱼ \ Qⱼ))`. -/
def imp (E Q T : Fin (n + 1) → Finset α) (k : Fin (n + 1)) : Finset α :=
  (univ.filter (· ≤ k)).inf fun j => T j ∪ (E j \ Q j)

lemma mem_imp {E Q T : Fin (n + 1) → Finset α} {k x} :
    x ∈ imp E Q T k ↔ ∀ j ≤ k, x ∈ T j ∪ (E j \ Q j) := by
  simp [imp, Finset.mem_inf]

/-- The recursion of Lemma D.1: `U₀ = T₀ ∨ (E₀ \ Q₀)`, `Uₖ = Uₖ₋₁ ∧ (Tₖ ∨ (Eₖ \ Qₖ))`. -/
lemma imp_succ (E Q T : Fin (n + 1) → Finset α) (k : Fin n) :
    imp E Q T k.succ = imp E Q T k.castSucc ∩ (T k.succ ∪ (E k.succ \ Q k.succ)) := by
  ext x
  simp only [mem_imp, mem_inter]
  refine ⟨fun h => ⟨fun j hj => h j (hj.trans (Fin.castSucc_le_succ k)), h _ le_rfl⟩,
    fun ⟨h, h'⟩ j hj => ?_⟩
  rcases hj.lt_or_eq with hj | rfl
  · exact h j (Fin.le_castSucc_iff.2 hj)
  · exact h'

lemma imp_isSub {E Q T : Fin (n + 1) → Finset α} (hT : IsSub E T) : IsSub E (imp E Q T) :=
  ⟨fun _ _ hij _ hx => mem_imp.2 fun j hj => mem_imp.1 hx j (hj.trans hij), fun k _ hx => by
    rcases mem_union.1 (mem_imp.1 hx k le_rfl) with h | h
    exacts [hT.2 k h, (mem_sdiff.1 h).1]⟩

/-- **Lemma D.1**: `imp` is the Heyting implication of the subobjects of `E`. -/
theorem lemma_D1 {E Q T V : Fin (n + 1) → Finset α} (hV : IsSub E V) :
    (∀ k, V k ∩ Q k ⊆ T k) ↔ ∀ k, V k ⊆ imp E Q T k := by
  constructor
  · intro h k x hx
    refine mem_imp.2 fun j hj => ?_
    have hxj : x ∈ V j := hV.1 hj hx
    by_cases hq : x ∈ Q j
    · exact mem_union_left _ (h j (mem_inter.2 ⟨hxj, hq⟩))
    · exact mem_union_right _ (mem_sdiff.2 ⟨hV.2 j hxj, hq⟩)
  · intro h k x hx
    rcases mem_union.1 (mem_imp.1 (h k (mem_inter.1 hx).1) k le_rfl) with h' | h'
    exacts [h', absurd (mem_inter.1 hx).2 (mem_sdiff.1 h').2]

/-- Definition D.2: `ψ_δ(T) = Σₖ δₖ μ(Tₖ)`. -/
def ψ (δ : Fin (n + 1) → ℝ) (μ : α → ℝ) (T : Fin (n + 1) → Finset α) : ℝ :=
  ∑ k, δ k * ∑ x ∈ T k, μ x

omit [Fintype α] [DecidableEq α] in
/-- **Lemma D.2**: `ψ_δ` is strictly increasing (`δ, μ > 0`). -/
theorem lemma_D2 {δ : Fin (n + 1) → ℝ} {μ : α → ℝ} (hδ : ∀ k, 0 < δ k) (hμ : ∀ x, 0 < μ x)
    {T T' : Fin (n + 1) → Finset α} (h : ∀ k, T k ⊆ T' k) (hne : T ≠ T') : ψ δ μ T < ψ δ μ T' := by
  obtain ⟨k, hk⟩ : ∃ k, T k ≠ T' k := by by_contra! h'; exact hne (funext h')
  refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (h j) fun x _ _ => (hμ x).le) (hδ j).le)
    ⟨k, mem_univ _, mul_lt_mul_of_pos_left ?_ (hδ k)⟩
  obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne (h k) hk)
  exact Finset.sum_lt_sum_of_subset (h k) hx hx' (hμ x) fun y _ _ => (hμ y).le

/-- **Erratum, Prop D.1**: with `n = 1`, one point, `T = (∅, ∅)` and `T' = Q = ({x}, ∅)`, the
"concavity" expression `ψ(Q⇒T) − ψ(T) − ψ(Q⇒T') + ψ(T')` equals `-δ₁`. -/
theorem propD1_counterexample (δ : Fin 2 → ℝ) :
    let E : Fin 2 → Finset Unit := fun _ => univ
    let T : Fin 2 → Finset Unit := fun _ => ∅
    let T' : Fin 2 → Finset Unit := ![univ, ∅]
    IsSub E T ∧ IsSub E T' ∧ (∀ k, T k ⊆ T' k) ∧
      ψ δ 1 (imp E T' T) - ψ δ 1 T - ψ δ 1 (imp E T' T') + ψ δ 1 T' = -δ 1 := by
  intro E T T'
  have h1 : imp E T' T = fun _ => ∅ := by funext k; fin_cases k <;> decide
  have h2 : imp E T' T' = fun _ => univ := by funext k; fin_cases k <;> decide
  refine ⟨⟨fun _ _ _ => subset_refl _, fun _ => empty_subset _⟩,
    ⟨fun i j hij => ?_, fun _ => subset_univ _⟩, fun _ => empty_subset _, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [T']
  · rw [h1, h2]; simp [ψ, T, T', Fin.sum_univ_two]

/-- **Erratum, Prop D.1**: for every `δ` satisfying the paper's hypothesis (`δ₀ > δ₁ > 0`), `ψ_δ` is
not concave. -/
theorem propD1_false (δ : Fin 2 → ℝ) (hδ : 0 < δ 1) :
    ¬ ∀ (E Q T T' : Fin 2 → Finset Unit), IsSub E Q → IsSub E T → IsSub E T' → (∀ k, T k ⊆ T' k) →
      0 ≤ ψ δ 1 (imp E Q T) - ψ δ 1 T - ψ δ 1 (imp E Q T') + ψ δ 1 T' := fun h => by
  obtain ⟨hT, hT', hle, heq⟩ := propD1_counterexample δ
  have := h _ _ _ _ hT' hT hT' hle
  rw [heq] at this; linarith
end Chains
