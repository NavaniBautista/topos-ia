/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin §3.3: conditioning of theories (Props 3.1–3.2)

Propositions and theories at a layer live in a Heyting algebra `Ω` (the logic of the topos).
Conditioning a theory `T` by a proposition `Q` is `T | Q = (Q ⇒ T)`. This is the largest theory
`T'` with `Q ∧ T' ≤ T`.

* **Prop 3.1** (`prop_3_1`): conditioning is an action of the monoid `A_P = {Q | P ≤ Q}` (under `∧`,
  unit `⊤`): `T | ⊤ = T`, `(T | Q) | Q' = T | (Q ∧ Q')`, and `A_P` is closed under `∧`.
* **Prop 3.2** (`prop_3_2`): conditioning by `Q ∈ A_P` preserves the theories excluding `P`.
-/

namespace Semantic

variable {Ω : Type*} [HeytingAlgebra Ω]

/-- Conditioning: `T | Q = (Q ⇒ T)`. -/
def cond (T Q : Ω) : Ω := Q ⇨ T

/-- `T | Q` is the largest theory `T'` with `Q ∧ T' ≤ T`. -/
lemma le_cond {T Q T' : Ω} : T' ≤ cond T Q ↔ Q ⊓ T' ≤ T := by
  rw [cond, le_himp_iff, inf_comm]

/-- **Prop 3.1**: conditioning is an action of the monoid `A_P = {Q | P ≤ Q}` under `∧`. -/
theorem prop_3_1 (P : Ω) :
    (P ≤ ⊤) ∧ (∀ Q Q', P ≤ Q → P ≤ Q' → P ≤ Q ⊓ Q') ∧
      (∀ T : Ω, cond T ⊤ = T) ∧ ∀ T Q Q' : Ω, cond (cond T Q) Q' = cond T (Q ⊓ Q') :=
  ⟨le_top, fun _ _ h h' => le_inf h h', fun T => top_himp, fun T Q Q' => by
    simp only [cond, himp_himp, inf_comm]⟩

/-- **Prop 3.2**: conditioning by `Q ≥ P` preserves the theories that exclude `P` (`T ∧ P = ⊥`). -/
theorem prop_3_2 {P Q T : Ω} (hQ : P ≤ Q) (hT : T ⊓ P = ⊥) : cond T Q ⊓ P = ⊥ := by
  refine le_bot_iff.1 ?_
  calc cond T Q ⊓ P ≤ T ⊓ P :=
        le_inf (le_trans (inf_le_inf_left _ hQ)
            (by rw [inf_comm]; exact le_cond.1 le_rfl)) inf_le_right
    _ = ⊥ := hT

end Semantic
