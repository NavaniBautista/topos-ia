import ToposIA.Logic
import ToposIA.Invariance

/-!
# Symmetry: what an invariant layer can decide

When a group `H` acts on the samples and the states of a point `y` of the site do not change under the action
(`obs y (h • ω) = obs y ω`, for example a model averaged over rotations), every proposition decided at `y` is
`H`-invariant: the logic of that layer lives in the Boolean topos of `H`-sets, whose atoms are the orbits
(`Invariance.isAtom_iff`). On the architecture side, an `H`-equivariant linear layer has exactly as many free
parameters as there are orbits on pairs (`Invariance.finrank_invWeights`); for translations these layers are the
convolutions (`Invariance.translation_invariant_iff_conv`).
-/

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} (ε : Ω → ∀ b, Input b → E b)

/-- **An invariant layer decides only invariant propositions.** -/
theorem decided_invariant {H : Type*} [Group H] [MulAction H Ω] {y : X G}
    (hinv : ∀ (h : H) ω, obs f w ε y (h • ω) = obs f w ε y ω) {P : Set Ω} (hP : Decided f w ε y P) :
    P ∈ Invariance.invariantSets H Ω := by
  rw [Invariance.mem_invariantSets]
  intro h ω hω
  rw [← (decided_iff_saturated f w ε y P).1 hP]
  exact ⟨ω, hω, (hinv h ω).symm⟩

/-- If the inputs of the data are invariant, every point of the site is invariant, so every decided proposition is
invariant. -/
theorem decided_invariant_of_inputs {H : Type*} [Group H] [MulAction H Ω]
    (hε : ∀ (h : H) ω, ε (h • ω) = ε ω) {y : X G} {P : Set Ω} (hP : Decided f w ε y P) :
    P ∈ Invariance.invariantSets H Ω :=
  decided_invariant f w ε (fun h ω => by unfold obs; rw [run_congr f w ε (hε h ω)]) hP

end Γ
