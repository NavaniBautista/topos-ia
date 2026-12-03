/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Functioning

/-!
# A network on data

A network fed with data is a structure `N : Net G Ω`: on the graph `G`, the spaces of activities
`N.E b` and of weights `N.W b` and the layer maps `N.f b` (BB §1.1), the trained weights `N.w`,
and for each sample `ω` of a type `Ω` the activities of the input layers (`N.ε ω`). Running the
network on a sample gives the unique global section of the functioning presheaf with those inputs
(`run`); restricting it to a point `y` of the site gives the **observable** of `y` (`obs`), and the
samples that `y` cannot tell apart form its **states** (`states`, a partition of `Ω`).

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

/-- **A network fed with data.** On the graph `G`: the layers' spaces of activities and of weights
and the layer maps (BB §1.1), the weights of the trained network, and the inputs of each sample. -/
structure Net (G : Γ) (Ω : Type*) where
  /-- The space of activities of each layer (BB's `X_b`). -/
  E : G.V → Type
  /-- The space of weights of each layer (BB's `W_b`). -/
  W : G.V → Type
  /-- The layer maps: the activity of `b` from its weights and the activities of its
  predecessors. -/
  f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b
  /-- The weights of the trained network. -/
  w : ∀ b, W b
  /-- The activities of the input layers on each sample. -/
  ε : Ω → ∀ b, Input b → E b

variable {G : Γ} {Ω : Type*} (N : Net G Ω)

/-- Running the network on a sample: the unique global section of `X^w` with the sample's inputs. -/
noncomputable def run (ω : Ω) : (Xw N.f N.w).sections :=
  (section_input_unique (f := N.f) (w := N.w) (N.ε ω)).choose

lemma run_inputs (ω : Ω) : inputs (run N ω) = N.ε ω :=
  (section_input_unique (f := N.f) (w := N.w) (N.ε ω)).choose_spec.1

/-- The run depends only on the inputs of the sample. -/
lemma run_congr {ω ω' : Ω} (h : N.ε ω = N.ε ω') : run N ω = run N ω' :=
  (section_input_unique (f := N.f) (w := N.w) (N.ε ω')).unique (by rw [run_inputs, h])
    (run_inputs N ω')

/-- The run is the forward pass: it satisfies every layer equation. -/
lemma run_globalEq (ω : Ω) : GlobalEq N.f N.w (val (run N ω)) := globalEq_val _

/-- **The run of `ω` is the only family of activities that satisfies every layer equation and has
the inputs of `ω`.** -/
lemma val_run_eq {ω : Ω} {ξ : ∀ b, N.E b} (hg : GlobalEq N.f N.w ξ)
    (hi : ∀ b (hb : Input b), ξ b = N.ε ω b hb) : val (run N ω) = ξ := by
  have hs : val ((sectionsEquiv N.f N.w).symm ⟨ξ, hg⟩) = ξ :=
    congrArg Subtype.val ((sectionsEquiv N.f N.w).apply_symm_apply ⟨ξ, hg⟩)
  rw [(section_input_unique (f := N.f) (w := N.w) (N.ε ω)).unique (run_inputs N ω)
    (funext fun b => funext fun hb => (congrFun hs b).trans (hi b hb)), hs]

/-- The observable of a point `y` of the site: the local forward pass on `↓y` of each sample. -/
noncomputable def obs (y : X G) (ω : Ω) : Loc N.f N.w y := (run N ω).1 (op y)

/-- **The observables form a cone over the functioning presheaf.** -/
theorem obs_res {x y : X G} (h : x ≤ y) (ω : Ω) : obs N x ω = (obs N y ω).res h :=
  ((run N ω).2 (homOfLE h).op).symm

theorem obs_comp {x y : X G} (h : x ≤ y) : obs N x = Loc.res h ∘ obs N y :=
  funext (obs_res N h)

/-- The states of a point of the site: the samples it cannot tell apart. -/
noncomputable def states (y : X G) : Setoid Ω := Setoid.ker (obs N y)

/-- **The states coarsen down the site**: what `x ≤ y` distinguishes, `y` distinguishes too. -/
theorem states_mono {x y : X G} (h : x ≤ y) : states N y ≤ states N x := by
  intro ω ω' (e : obs N y ω = obs N y ω')
  change obs N x ω = obs N x ω'
  rw [obs_res N h, obs_res N h, e]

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
