/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Functioning

/-!
# A network on data

A dataset is a type `Ω` of samples with, for each sample, the activities of the input layers (`ε : Ω
→ ∀ b, Input b → E b`). Running the network on a sample gives the unique global section of the
functioning presheaf with those inputs (`run`); restricting it to a point `y` of the site gives the
**observable** of `y` (`obs`), and the samples that `y` cannot tell apart form its **states**
(`states`, a partition of `Ω`).

Main results.

* `obs_res`: the observables form a cone over the functioning presheaf: along `x ≤ y` the observable
  of `x` is the restriction of the observable of `y`. In words: what a point of the site sees is
  computed from what the points above it see.
* `states_mono`: hence the partitions coarsen down the site: `x ≤ y → states y ≤ states x` (`≤` of
  `Setoid` = finer). The site of the network acts on the data as a presheaf of partitions; this is
  the single object from which the logic (`ToposIA.Logic`) and the information
  (`ToposIA.Information`) of the network are read.
-/

open CategoryTheory Opposite

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} (ε : Ω → ∀ b, Input b → E b)

/-- Running the network on a sample: the unique global section of `X^w` with the sample's inputs. -/
noncomputable def run (ω : Ω) : (Xw f w).sections :=
  (section_input_unique (f := f) (w := w) (ε ω)).choose

lemma run_inputs (ω : Ω) : inputs (run f w ε ω) = ε ω :=
  (section_input_unique (f := f) (w := w) (ε ω)).choose_spec.1

/-- The run depends only on the inputs of the sample. -/
lemma run_congr {ω ω' : Ω} (h : ε ω = ε ω') : run f w ε ω = run f w ε ω' :=
  (section_input_unique (f := f) (w := w) (ε ω')).unique (by rw [run_inputs, h])
    (run_inputs f w ε ω')

/-- The run is the forward pass: it satisfies every layer equation. -/
lemma run_globalEq (ω : Ω) : GlobalEq f w (val (run f w ε ω)) := globalEq_val _

/-- **The run of `ω` is the only family of activities that satisfies every layer equation and has
the inputs of `ω`.** -/
lemma val_run_eq {ω : Ω} {ξ : ∀ b, E b} (hg : GlobalEq f w ξ)
    (hi : ∀ b (hb : Input b), ξ b = ε ω b hb) : val (run f w ε ω) = ξ := by
  have hs : val ((sectionsEquiv f w).symm ⟨ξ, hg⟩) = ξ :=
    congrArg Subtype.val ((sectionsEquiv f w).apply_symm_apply ⟨ξ, hg⟩)
  rw [(section_input_unique (f := f) (w := w) (ε ω)).unique (run_inputs f w ε ω)
    (funext fun b => funext fun hb => (congrFun hs b).trans (hi b hb)), hs]

/-- The observable of a point `y` of the site: the local forward pass on `↓y` of each sample. -/
noncomputable def obs (y : X G) (ω : Ω) : Loc f w y := (run f w ε ω).1 (op y)

/-- **The observables form a cone over the functioning presheaf.** -/
theorem obs_res {x y : X G} (h : x ≤ y) (ω : Ω) : obs f w ε x ω = (obs f w ε y ω).res h :=
  ((run f w ε ω).2 (homOfLE h).op).symm

theorem obs_comp {x y : X G} (h : x ≤ y) : obs f w ε x = Loc.res h ∘ obs f w ε y :=
  funext (obs_res f w ε h)

/-- The states of a point of the site: the samples it cannot tell apart. -/
noncomputable def states (y : X G) : Setoid Ω := Setoid.ker (obs f w ε y)

/-- **The states coarsen down the site**: what `x ≤ y` distinguishes, `y` distinguishes too. -/
theorem states_mono {x y : X G} (h : x ≤ y) : states f w ε y ≤ states f w ε x := by
  intro ω ω' (e : obs f w ε y ω = obs f w ε y ω')
  change obs f w ε x ω = obs f w ε x ω'
  rw [obs_res f w ε h, obs_res f w ε h, e]

/-! ## Finiteness of the site -/

/-- An injection of `Γ̄`'s vertices into `V × Fin 3`. -/
def Fork.code : Fork G → G.V × Fin 3
  | .orig a => (a, 0)
  | .star a _ => (a, 1)
  | .tang a _ => (a, 2)

lemma Fork.code_injective : Function.Injective (Fork.code (G := G)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [Fork.code]

instance : Finite (Fork G) := Finite.of_injective _ Fork.code_injective

instance : Finite (X G) := Subtype.finite

end Γ
