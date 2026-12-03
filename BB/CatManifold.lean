/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Functioning

/-!
# Belfiore–Bennequin §3.1: ordinary cat's manifolds

BB p. 45. A proposition `P_out` about the input, read on the output layers, is a map
`P : ∏_{b output} X_b → Ω_Set = {0, 1}`. BB enlarge `C` by terminal layers: `B★` (the product of the outputs),
`B`, a layer `ω_b` with state space `Ω_b = Bool` and weight `P` on the arrow `B ← ω_b`, and a last layer `ω_1`
whose state space is a singleton `★₁`, with `★₁ ↦ 1`. This gives `C₊` and an extension `X^w₊` of `X^w`.
Their claim:

> "The space of sections singletons of `X^w₊` is identified naturally with the space of sections of `X^w`
> such that the output satisfies `P_out`."

**Model.** A section of `X^w₊` is a section `ξ` of `X^w` (the layer equations, `Γ.IsSection`) together with
the values on the new layers, compatible with their restriction maps: on `B` the tuple of output activities
(the restrictions of the product are the projections), on `ω_b` the value of `P` on that tuple, and on `ω_1`
the point `★₁`, whose restriction to `ω_b` is `1`.

* `extEquiv`: sections of `X^w₊` ≃ sections of `X^w` whose output satisfies `P` (the claim).
* `ext_subsingleton`, `ext_nonempty_iff`: with prescribed inputs there is at most one, and there is one iff the
  unique functioning (`section_existsUnique`) affirms `P`. So the cat's manifold of `P`, as a subset of
  inputs, is `{ε | P (output of the functioning with inputs ε) = 1}`.
-/

namespace Γ

section CatManifold

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) (ε : ∀ b, (∀ b', ¬ G.adj b' b) → E b)

/-- The activities of the output layers (the state space of `B★`, a product). -/
abbrev OutAct (E : G.V → Type) := ∀ b : {b // G.Output b}, E b.1

/-- The output tuple of a family of activities (restriction from `B★` to each output: a projection). -/
def outOf (ξ : ∀ b, E b) : OutAct (G := G) E := fun b => ξ b.1

/-- A section of the extended presheaf `X^w₊` on `C₊` (BB p. 45): a section of `X^w` and values on `B`, `ω_b`,
`ω_1` compatible with the new restriction maps. -/
structure ExtSection (P : OutAct (G := G) E → Bool) where
  /-- the values on the layers of `C` -/
  ξ : ∀ b, E b
  /-- the value on `B` (through `B★`) -/
  xB : OutAct (G := G) E
  /-- the value on `ω_b`, in `Ω_b = Bool` -/
  ωb : Bool
  /-- the value on `ω_1`, the singleton `★₁` -/
  ω1 : Unit
  sec : IsSection f w ε ξ
  hB : xB = outOf ξ
  hP : ωb = P xB
  h1 : ωb = true

/-- **BB §3.1**: sections of `X^w₊` are exactly the sections of `X^w` whose output satisfies `P`. -/
def extEquiv (P : OutAct (G := G) E → Bool) :
    ExtSection f w ε P ≃ {ξ : ∀ b, E b // IsSection f w ε ξ ∧ P (outOf ξ) = true} where
  toFun s := ⟨s.ξ, s.sec, by rw [← s.hB, ← s.hP, s.h1]⟩
  invFun t := ⟨t.1, outOf t.1, true, (), t.2.1, rfl, t.2.2.symm, rfl⟩
  left_inv s := by
    obtain ⟨ξ, xB, ωb, ω1, sec, hB, hP, h1⟩ := s
    subst hB; subst h1; rfl
  right_inv t := rfl

/-- With prescribed inputs, `X^w₊` has at most one section ("sections singletons"). -/
theorem ext_subsingleton (P : OutAct (G := G) E → Bool) : Subsingleton (ExtSection f w ε P) := by
  refine ⟨fun s t => (extEquiv f w ε P).injective (Subtype.ext ?_)⟩
  obtain ⟨ξ₀, -, huniq⟩ := section_existsUnique f w ε
  exact (huniq _ ((extEquiv f w ε P) s).2.1).trans (huniq _ ((extEquiv f w ε P) t).2.1).symm

/-- `X^w₊` has a section iff the unique functioning with these inputs affirms `P` at the output: the cat's
manifold of `P` is the set of inputs whose functioning makes `P` true. -/
theorem ext_nonempty_iff (P : OutAct (G := G) E → Bool) (ξ₀ : ∀ b, E b) (h₀ : IsSection f w ε ξ₀) :
    Nonempty (ExtSection f w ε P) ↔ P (outOf ξ₀) = true := by
  obtain ⟨_, -, huniq⟩ := section_existsUnique f w ε
  constructor
  · rintro ⟨s⟩
    have h1 : s.ξ = ξ₀ := (huniq _ s.sec).trans (huniq _ h₀).symm
    rw [← h1, ← s.hB, ← s.hP, s.h1]
  · intro hP
    exact ⟨(extEquiv f w ε P).symm ⟨ξ₀, h₀, hP⟩⟩

end CatManifold

end Γ
