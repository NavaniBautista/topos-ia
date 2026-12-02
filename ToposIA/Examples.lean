import ToposIA.Gluing
import ToposIA.Learning

/-!
# A concrete network: the theorems are not vacuous

Noise is modelled as **one more input layer**: a stochastic network is a deterministic network some of whose inputs
are random. The sample space is then `data × noise`, and a proposition about the data is a set that ignores the
noise. With continuous, injective layers and no noise every layer separates every sample (all propositions are
decided everywhere), so noise or quantization is what makes the logic and the information non-trivial.

The network `xn` (all activities in `Bool`):

```
  0 (data d) ──→ 3 = d          (a copy)
  0 ──┐
      ├──→ 2 = d xor n           (convergent: tips 0 and 1)
  1 (noise n) ┘
```

For `P = "d = true"`:
* `decided_data`: the data layer decides `P`;
* `not_decided_xor`: the layer `2 = d xor n` does **not** decide `P` (one-time pad);
* `decided_tang`: the tang of `2`, which glues the two tips (`ToposIA.Gluing`), decides `P` again.

And for `Q = "d xor n"` (`synergy`): neither branch (data, noise) decides `Q`, the tang that glues them does.

So along the network the same proposition is decided, lost, and recovered by gluing. This is what the topos is
about: the convergent layer alone has lost `P`, its tang has not.
-/

open CategoryTheory

namespace Γ

namespace XorNet

/-- Edges: `0 → 2`, `1 → 2`, `0 → 3`. -/
def adj (x y : Fin 4) : Prop := (x.val, y.val) ∈ [(0, 2), (1, 2), (0, 3)]

instance : DecidableRel adj := by unfold adj; infer_instance

/-- The network. -/
abbrev xn : Γ where
  V := Fin 4
  adj := adj
  no_loop := by unfold adj; decide
  directed a b h₁ h₂ := by
    have key : ∀ x y, adj x y → x < y := by unfold adj; decide
    have mono : ∀ {a b}, Relation.ReflTransGen adj a b → a ≤ b := fun h => by
      induction h with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans (key _ _ e).le
    exact le_antisymm (mono h₁) (mono h₂)

lemma c2 : Conv (G := xn) 2 := by decide

/-- The layers: `2 = d xor n`, `3 = d`; the inputs are given by the data. -/
def f (b : Fin 4) (_ : Unit) (ins : {b' // xn.adj b' b} → Bool) : Bool :=
  if h : b = 2 then xor (ins ⟨0, h ▸ by decide⟩) (ins ⟨1, h ▸ by decide⟩)
  else if h3 : b = 3 then ins ⟨0, h3 ▸ by decide⟩ else false

/-- A sample is `(d, n)`; input `0` reads `d`, input `1` reads `n`. -/
def ε (ω : Bool × Bool) (b : Fin 4) (_ : Input (G := xn) b) : Bool := if b = 0 then ω.1 else ω.2

/-- `P = "the data bit is true"`. -/
def P : Set (Bool × Bool) := {ω | ω.1 = true}


lemma run_input (ω : Bool × Bool) {b : Fin 4} (hb : Input (G := xn) b) : val (run (G := xn) f (fun _ => ()) ε ω) b = ε ω b hb :=
  by have h := congrFun (congrFun (run_inputs (G := xn) f (fun _ => ()) ε ω) b) hb; simpa [inputs] using h

lemma run_0 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 0 = ω.1 := by
  rw [run_input ω (by decide)]; rfl

lemma run_1 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 1 = ω.2 := by
  rw [run_input ω (by decide)]; rfl

lemma run_2 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 2 = xor ω.1 ω.2 := by
  rw [run_globalEq (G := xn) f (fun _ => ()) ε ω 2 (by decide)]
  simp only [f, dite_true]
  rw [← run_0 ω, ← run_1 ω]

/-- Below the layer `2` there is only `2`. -/
lemma le_two {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 2) : b = 2 := by
  obtain ⟨c, hc, p⟩ := reach_orig (show R (G := xn) (.orig 2) (.orig b) from h)
  cases hc
  rcases p.cases_head with h' | ⟨d, e, -⟩
  · exact h'.symm
  · exact absurd e (by revert d; unfold xn adj; decide)

theorem decided_data : Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) P := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 0 le_rfl
  rw [run_0 ω, run_0 ω'] at this
  exact hω' (show ω'.1 = true by rw [← this]; exact hω)

theorem not_decided_xor : ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2) P := by
  rw [decided_iff_separates]
  intro h
  refine h (true, true) (false, false) rfl (by simp [P]) ((obs_eq_iff _ _ _ _ _).2 fun b hb => ?_)
  obtain rfl := le_two hb
  rw [run_2, run_2]; rfl

theorem decided_tang : Decided (G := xn) f (fun _ => ()) ε (tang c2) P := by
  rw [decided_iff_separates]
  intro ω ω' hω hω' e
  have := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 0 (tip_le_tang c2 (by decide))
  rw [run_0 ω, run_0 ω'] at this
  exact hω' (show ω'.1 = true by rw [← this]; exact hω)

/-- **Decided, lost, recovered by gluing.** -/
theorem nonvacuous :
    Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) P ∧
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 2) P ∧
    Decided (G := xn) f (fun _ => ()) ε (tang c2) P :=
  ⟨decided_data, not_decided_xor, decided_tang⟩

/-- In particular the layer `2` lies in the open "undecided", a non-trivial truth value of the topos. -/
theorem undecided_nontrivial :
    lpt (G := xn) 2 ∈ undecided (G := xn) f (fun _ => ()) ε P ∧ tang c2 ∉ undecided (G := xn) f (fun _ => ()) ε P :=
  ⟨not_decided_xor, fun h => h decided_tang⟩

/-! ## Synergy: a label that only the gluing knows -/

/-- `Q = "d xor n = true"`. -/
def Q : Set (Bool × Bool) := {ω | xor ω.1 ω.2 = true}

lemma sink {c : Fin 4} (hc : ∀ d, ¬ xn.adj c d) {u : Fork xn} (h : R (.orig c) u) : u = .orig c := by
  rcases h.cases_head with h' | ⟨v, e, -⟩
  · exact h'.symm
  · cases v <;> simp [Γ.E] at e
    exact absurd e.1 (hc _)

/-- Below the noise layer `1` there is only `1` (its edge into the convergent `2` is replaced by the fork). -/
lemma le_one {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 1) : b = 1 := by
  rcases (show R (G := xn) (.orig 1) (.orig b) from h).cases_head with h' | ⟨v, e, -⟩
  · cases h'; rfl
  · cases v with
    | orig c =>
      have : xn.adj 1 c ∧ ¬ Conv (G := xn) c := by simpa [Γ.E] using e
      have key : ∀ c : Fin 4, ¬ (xn.adj 1 c ∧ ¬ Conv (G := xn) c) := by unfold Conv; decide
      exact absurd this (key c)
    | _ => simp [Γ.E] at e

/-- Below the data layer `0` there are only `0` and its copy `3`. -/
lemma le_zero {b : Fin 4} (h : lpt (G := xn) b ≤ lpt (G := xn) 0) : b = 0 ∨ b = 3 := by
  rcases (show R (G := xn) (.orig 0) (.orig b) from h).cases_head with h' | ⟨v, e, p⟩
  · cases h'; exact .inl rfl
  · cases v with
    | orig c =>
      have : xn.adj 0 c ∧ ¬ Conv (G := xn) c := by simpa [Γ.E] using e
      have key : ∀ c : Fin 4, xn.adj 0 c ∧ ¬ Conv (G := xn) c → c = 3 := by unfold Conv; decide
      have hc : c = 3 := key c this
      subst hc
      have := sink (by decide) p
      cases this; exact .inr rfl
    | _ => simp [Γ.E] at e

lemma run_3 (ω : Bool × Bool) : val (run (G := xn) f (fun _ => ()) ε ω) 3 = ω.1 := by
  rw [run_globalEq (G := xn) f (fun _ => ()) ε ω 3 (by decide)]
  simp only [f]
  rw [← run_0 ω]
  rfl

/-- **Synergy at a merge.** Neither branch decides `d xor n`, the tang that glues them does. -/
theorem synergy :
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 0) Q ∧
    ¬ Decided (G := xn) f (fun _ => ()) ε (lpt (G := xn) 1) Q ∧
    Decided (G := xn) f (fun _ => ()) ε (tang c2) Q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [decided_iff_separates]
    intro h
    refine h (true, false) (true, true) rfl (by simp [Q]) ((obs_eq_iff _ _ _ _ _).2 fun b hb => ?_)
    rcases le_zero hb with rfl | rfl
    · rw [run_0, run_0]
    · rw [run_3, run_3]
  · rw [decided_iff_separates]
    intro h
    refine h (true, false) (false, false) rfl (by simp [Q]) ((obs_eq_iff _ _ _ _ _).2 fun b hb => ?_)
    obtain rfl := le_one hb
    rw [run_1, run_1]
  · rw [decided_iff_separates]
    intro ω ω' hω hω' e
    have h0 := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 0 (tip_le_tang c2 (by decide))
    have h1 := (obs_eq_iff (G := xn) f (fun _ => ()) ε ω ω').1 e 1 (tip_le_tang c2 (by decide))
    rw [run_0, run_0] at h0
    rw [run_1, run_1] at h1
    exact hω' (show xor ω'.1 ω'.2 = true by rw [← h0, ← h1]; exact hω)

end XorNet

end Γ
