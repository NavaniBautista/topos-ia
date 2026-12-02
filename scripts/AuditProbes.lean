/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA

/-!
# Audit probes (`AUDITORIA_FINAL.md`)

Three facts found by the final audit, checked against the library. They are evidence, not part of
the theory: when the findings are fixed (`PLAN_SEMINARIO.md`), probes 1 and 3 become library
theorems and probe 2 must stop compiling (the QLL encoding is replaced), so this file is deleted.

1. (H-02) In `xn` the tang of `2` decides **every** proposition: its tips are the two inputs. So
   "decided, lost and recovered by gluing" describes no computation.
2. (H-09) The QLL negation of "`y` decides `P`" is Boolean-true for every network, point and
   proposition: the mixing atoms are `≥ 0`, so the formula sits on the boundary `0`.
3. (H-03) Excluded middle fails in the Alexandrov truth values of **any** poset with `x < y`, with no
   data at all.
-/

open Γ

/-- Probe 1 (H-02): the tang of `xn` decides every proposition. -/
example (Q : Set (Bool × Bool)) :
    Decided (G := XorNet.xn) XorNet.f (fun _ => ()) XorNet.ε (tang XorNet.conv_two) Q := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have h0 := (obs_eq_iff (G := XorNet.xn) XorNet.f (fun _ => ()) XorNet.ε ω ω').1 e 0
    (tip_le_tang XorNet.conv_two (by decide))
  have h1 := (obs_eq_iff (G := XorNet.xn) XorNet.f (fun _ => ()) XorNet.ε ω ω').1 e 1
    (tip_le_tang XorNet.conv_two (by decide))
  rw [XorNet.run_0, XorNet.run_0] at h0
  rw [XorNet.run_1, XorNet.run_1] at h1
  exact hω' (Prod.ext h0 h1 ▸ hω)

lemma semInf_andList_nonneg {k : ℕ} (y : Fin k → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin k)
    (l : List (Fin k)) : 0 ≤ QLL.semInf y (QLL.andList i l) := by
  induction l generalizing i with
  | nil => exact hy i
  | cons j l ih => exact le_max_of_le_left (hy i)

/-- Probe 2 (H-09): the QLL negation of "`y` decides `P`" always holds. -/
example {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
    (w : ∀ b, W b) {Ω : Type} [Fintype Ω] (ε : Ω → ∀ b, Input b → E b) (y : X G) (P : Set Ω) (i) :
    QLL.semB (atoms f w ε y P) (.neg (decidedFormula f w ε y i)) := by
  show 0 ≤ QLL.semInf _ _
  exact semInf_andList_nonneg _ (fun j => by unfold atoms mixing; exact Nat.cast_nonneg _) _ _

/-- Probe 3 (H-03): excluded middle fails at `y` for `U = ↓x`, in any poset with `x < y`. -/
example {α : Type*} [PartialOrder α] {x y : α} (h : x < y) :
    y ∉ (LowerSet.Iic x ⊔ (LowerSet.Iic x)ᶜ) := by
  rintro (hy | hy)
  · exact h.not_ge hy
  · exact (DoubleNeg.mem_compl_iff _ _).1 hy x h.le le_rfl
