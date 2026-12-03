/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Minimal
import Mathlib.Order.UpperLower.Principal
import Mathlib.Tactic.Push

/-!
# The classical shadow of the logic of a network: double negation on a finite poset

On the poset `X` of a network with the lower Alexandrov topology (BB §1.5: the opens are the lower
sets), the truth values of the topos `Sh(X)` are the lower sets, a Heyting algebra. Caicedo (*Lógica
de los haces de estructuras*, 1995, Thm 3.2) reads double negation geometrically: `⊩ ¬¬φ` at `x` iff
`φ` is forced on a dense set around `x`. On a finite poset this becomes:

* `mem_compl_iff`: `x ∈ ¬U` iff no point below `x` lies in `U`.
* `mem_sup_compl_iff`, `notMem_sup_compl_Iic`: `U ∨ ¬U` fails at `y` as soon as `U` contains a point
  below `y` but not `y` itself. So excluded middle fails in the truth values of **every** poset with
  two comparable points, whatever the data.
* `mem_compl_compl_iff` (finite, or well-founded, posets): `x ∈ ¬¬U` iff **every minimal point below
  `x` lies in `U`**.
* `dense_iff`: `¬¬U = ⊤` (`U` is dense) iff `U` contains all the minimal points.
* `regularEquiv`: the regular truth values (`¬¬U = U`) are in order-preserving bijection with the
  subsets of the minimal points. The truth values of the double-negation subtopos are `𝒫(Min X)`, a
  Boolean algebra, and the "classical shadow" of the network's logic lives on its minimal points (in
  BB, the output layers and the tips; Thm 1.2).

*Idea.* `¬V` is the largest lower set disjoint from `V`, so `x ∈ ¬¬U` iff every `y ≤ x` sees some
point of `U` below it. In a well-founded poset every `y` sits above a minimal point. A minimal point
sees only itself, so the condition reduces to the minimal points.
-/

namespace DoubleNeg

variable {α : Type*} [PartialOrder α]

/-- `x ∈ ¬U` iff no point below `x` lies in `U`. -/
lemma mem_compl_iff (U : LowerSet α) (x : α) : x ∈ Uᶜ ↔ ∀ y ≤ x, y ∉ U := by
  rw [← LowerSet.Iic_le, le_compl_iff_disjoint_right, disjoint_iff, ← SetLike.coe_set_eq,
    LowerSet.coe_inf, LowerSet.coe_bot, Set.eq_empty_iff_forall_notMem]
  simp only [LowerSet.coe_Iic, Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, not_and]

/-- **Excluded middle, pointwise**: `y ∈ U ∨ ¬U` iff `y ∈ U` or no point below `y` lies in `U`. -/
lemma mem_sup_compl_iff (U : LowerSet α) (y : α) : y ∈ U ⊔ Uᶜ ↔ y ∈ U ∨ ∀ x ≤ y, x ∉ U :=
  LowerSet.mem_sup_iff.trans (or_congr_right (mem_compl_iff U y))

/-- `U ∨ ¬U` fails at `y` when `U` contains a point below `y` but not `y` itself. -/
lemma notMem_sup_compl {U : LowerSet α} {x y : α} (hxy : x ≤ y) (hx : x ∈ U) (hy : y ∉ U) :
    y ∉ U ⊔ Uᶜ :=
  fun h => ((mem_sup_compl_iff U y).1 h).elim hy fun hc => hc x hxy hx

/-- **Excluded middle fails in every poset with two comparable points**, with no data at all: for
`x < y`, the truth value `↓x` does not satisfy `↓x ∨ ¬↓x` at `y`. -/
theorem notMem_sup_compl_Iic {x y : α} (h : x < y) : y ∉ LowerSet.Iic x ⊔ (LowerSet.Iic x)ᶜ :=
  notMem_sup_compl h.le le_rfl h.not_ge

lemma mem_compl_compl_iff' (U : LowerSet α) (x : α) : x ∈ Uᶜᶜ ↔ ∀ y ≤ x, ∃ z ≤ y, z ∈ U := by
  simp_all [mem_compl_iff]

/-- Every point of a well-founded poset lies above a minimal point. -/
lemma exists_isMin_le [WellFoundedLT α] (x : α) : ∃ m ≤ x, IsMin m := by
  obtain ⟨m, hm, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun _ => True) x trivial
  exact ⟨m, hm, fun c hc => hmin.2 trivial hc⟩

/-- **Double negation on a well-founded (e.g. finite) poset**: `x ∈ ¬¬U` iff every minimal point
below `x` lies in `U`. -/
theorem mem_compl_compl_iff [WellFoundedLT α] (U : LowerSet α) (x : α) :
    x ∈ Uᶜᶜ ↔ ∀ m ≤ x, IsMin m → m ∈ U := by
  rw [mem_compl_compl_iff']
  constructor
  · intro h m hmx hm
    obtain ⟨z, hzm, hz⟩ := h m hmx
    rwa [le_antisymm hzm (hm hzm)] at hz
  · intro h y hyx
    obtain ⟨m, hmy, hm⟩ := exists_isMin_le y
    exact ⟨m, hmy, h m (hmy.trans hyx) hm⟩

/-- **Density**: `U` is dense (`¬¬U = ⊤`) iff it contains every minimal point. -/
theorem dense_iff [WellFoundedLT α] (U : LowerSet α) : Uᶜᶜ = ⊤ ↔ ∀ m, IsMin m → m ∈ U := by
  constructor
  · intro h m hm
    have : m ∈ Uᶜᶜ := h ▸ LowerSet.mem_top
    exact (mem_compl_compl_iff U m).1 this m le_rfl hm
  · intro h
    refine eq_top_iff.2 fun x _ => (mem_compl_compl_iff U x).2 fun m _ hm => h m hm

/-- The lower set of points all of whose minimal predecessors lie in `S`. -/
def ofMin (S : Set {m : α // IsMin m}) : LowerSet α where
  carrier := {x | ∀ m ≤ x, (hm : IsMin m) → (⟨m, hm⟩ : {m : α // IsMin m}) ∈ S}
  lower' _ _ hyx hx m hmy hm := hx m (hmy.trans hyx) hm

/-- **The regular truth values are the subsets of the minimal points**: an order isomorphism between
`{U | ¬¬U = U}` and `𝒫(Min α)`. -/
def regularEquiv [WellFoundedLT α] :
    {U : LowerSet α // Uᶜᶜ = U} ≃o Set {m : α // IsMin m} where
  toFun U := {m | m.1 ∈ U.1}
  invFun S := ⟨ofMin S, by
    refine SetLike.ext fun x => ?_
    rw [mem_compl_compl_iff]
    constructor
    · intro h m hmx hm
      exact h m hmx hm m le_rfl hm
    · intro h m hmx hm y hym hy
      obtain rfl : y = m := le_antisymm hym (hm hym)
      exact h y hmx hy⟩
  left_inv U := by
    apply Subtype.ext
    ext x
    change (∀ m ≤ x, (hm : IsMin m) → m ∈ U.1) ↔ x ∈ U.1
    rw [← mem_compl_compl_iff, U.2]
  right_inv S := by
    ext ⟨m, hm⟩
    change (∀ n ≤ m, (hn : IsMin n) → (⟨n, hn⟩ : {m : α // IsMin m}) ∈ S) ↔ _
    constructor
    · intro h; exact h m le_rfl hm
    · intro h n hnm hn
      obtain rfl : n = m := le_antisymm hnm (hm hnm)
      exact h
  map_rel_iff' {U V} := by
    constructor
    · intro h
      change U.1 ≤ V.1
      intro x (hx : x ∈ U.1)
      rw [← U.2, mem_compl_compl_iff] at hx
      change x ∈ V.1
      rw [← V.2, mem_compl_compl_iff]
      exact fun m hmx hm => @h ⟨m, hm⟩ (hx m hmx hm)
    · intro h m hm
      exact h hm

end DoubleNeg
