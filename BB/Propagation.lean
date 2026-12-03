/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Semantic
import BB.Induction

/-!
# Belfiore–Bennequin §2.2–§3.4: propagation of theories between layers

For an arrow `α : U → U'`, `π^★ = λ_α : Ω_{U'} → Ω_U` transports propositions forward, and
`π_★ = τ'_α : Ω_U → Ω_{U'}` transports them back (feedback). Everything in §3.3–3.4 only uses the
following structure. The hypotheses are named explicitly at each use.

* (2.24) `π^★ ⊣ π_★`, a Galois connection (Lemma 2.4);
* (2.30) the strong hypothesis `π^★ ∘ π_★ = Id`;
* `π^★` preserves `∧`, `⇒` and `¬` (a Heyting morphism).

Results:

* **Lemma 2.4** (`lemma_2_4`), in the model where `F_α` is surjective on objects (connected components
  `f : X' ↠ X`): `λ = f(−)` and `τ' = f⁻¹(−)`. Then `λ ⊣ τ'`, and `λ ∘ τ' = Id`, which is (2.30). Also
  `λ P' = ⊥ → P' = ⊥`.
* **Lemma 3.1** (`lemma_3_1`): the monoids `A_{U,ξ,P} = {Q | P ≤ Q}` form a presheaf over `~A` for `π^★`.
* **Lemma 3.2 = Prop 3.3** (`lemma_3_2`): the theories excluding `P` form a presheaf over `~A` for
  `π^★`, compatible with conditioning.
* **Lemma 3.3** (`lemma_3_3`): over `~A'_strict` (`P' = π_★ P`), `π_★` preserves `A_P` and the theories
  excluding `P`. This needs `π_★ ⊥ = ⊥`, which is equivalent to "`π^★` reflects `⊥`" (`u_bot_iff`). It
  holds in the model of Lemma 2.4. It does **not** follow from (2.24), (2.30) and `π^★` Heyting
  (`lemma_3_3_needs_bot`). The paper uses it silently as `π_★¬P = ¬π_★P`.
* **Thm 3.1** (`thm_3_1`), and **Lemma 3.4** (3.52) (`lemma_3_4`): `π^★(π_★Q ⇒ T') = Q ⇒ π^★T'`.
  Functions of theories, transported by `π^★`, form a cosheaf of modules over the monoids transported
  by `π_★`. This holds under (2.30) with `π^★` preserving `⇒`. It also holds in the model of
  Lemma 2.4 (`thm_3_1_model`), where `π^★` is *not* Heyting.
* **(3.16)** (`eq_3_16`): `(π^★Q').T = π^★[Q'.π_★T]`, under (2.30) with `π^★` preserving `⇒`.
* **Hypothesis gaps, checked in the paper's own model** (Lemma 2.4: `λ = f(−)`, `τ' = f⁻¹(−)`, which
  satisfies the strong hypothesis (2.30)): **Lemma 3.2 / Prop 3.3** (`lemma_3_2_model_false`) and
  **(3.16)** (`eq_3_16_model_false`) fail. Both use `π^★¬ = ¬π^★`, which the image does not satisfy.
  So they need `λ` to be a Heyting morphism, an assumption the paper makes only for groupoid
  fibrations (end of §2.2). Brute force (`topos-experimento/tests/propagation_bruteforce.py`) agrees:
  Lemmas 2.4, 3.1, 3.3 and Thm 3.1 never fail in this model, while Lemma 3.2 and (3.16) do.
* `frobenius`: the dual identity `π_★(π^★Q ⇒ T) = Q ⇒ π_★T`. It is an auxiliary fact, not a
  statement of the paper.
-/

namespace Propagation

/-- **Lemma 2.4**, in the model of a functor surjective on components `f : X' ↠ X`: `λ = f(−)`,
`τ' = f⁻¹(−)`. `λ ⊣ τ'` (2.24), `λ ∘ τ' = Id` (2.30), and `λ` reflects `⊥`. -/
theorem lemma_2_4 {X' X : Type*} {f : X' → X} (hf : Function.Surjective f) :
    GaloisConnection (Set.image f) (Set.preimage f) ∧ (∀ Q, f '' (f ⁻¹' Q) = Q) ∧
      ∀ P', f '' P' = ⊥ → P' = ⊥ :=
  ⟨Set.image_preimage, fun _ => Set.image_preimage_eq _ hf, fun _ => Set.image_eq_empty.1⟩

variable {α β : Type*} [HeytingAlgebra α] [HeytingAlgebra β] {l : α → β} {u : β → α}

/-- **Lemma 3.1**: `P ≤ π^★P'` and `P' ≤ Q'` give `P ≤ π^★Q'`: `Q' ↦ π^★Q'` maps `A_{P'}` to `A_P`. -/
theorem lemma_3_1 (gc : GaloisConnection l u) {P : β} {P' Q' : α} (h : P ≤ l P') (h' : P' ≤ Q') :
    P ≤ l Q' :=
  h.trans (gc.monotone_l h')

/-- **Lemma 3.2 / Prop 3.3**: if `P ≤ π^★P'` and `T'` excludes `P'`, then `π^★T'` excludes `P`. -/
theorem lemma_3_2 (gc : GaloisConnection l u) (hneg : ∀ x, l xᶜ = (l x)ᶜ) {P : β} {P' T' : α}
    (h : P ≤ l P') (hT : T' ≤ P'ᶜ) : l T' ≤ Pᶜ :=
  (gc.monotone_l hT).trans ((hneg P').le.trans (compl_le_compl h))

/-- Under the strong hypothesis (2.30), an arrow of `~A′` ((3.10): `π_★P ≤ P'`) is an arrow of `~A`
((3.9): `P ≤ π^★P'`), so `~A′` is a subcategory of `~A` (p. 51). -/
theorem arrow_A'_to_A (gc : GaloisConnection l u) (hsec : ∀ T, l (u T) = T) {P : β} {P' : α}
    (h : u P ≤ P') : P ≤ l P' :=
  calc P = l (u P) := (hsec P).symm
    _ ≤ l P' := gc.monotone_l h

/-- Lemma 3.1 also holds over `~A′` under the strong hypothesis (p. 52). -/
theorem lemma_3_1_A' (gc : GaloisConnection l u) (hsec : ∀ T, l (u T) = T) {P : β} {P' Q' : α}
    (h : u P ≤ P') (h' : P' ≤ Q') : P ≤ l Q' :=
  lemma_3_1 gc (arrow_A'_to_A gc hsec h) h'

/-- **Corollary after Lemma 3.2** (p. 52): with the standard hypotheses plus the strong one (2.30),
the theories excluding `P`, with `π^★`, also form a presheaf over `~A′`. Like Lemma 3.2 it needs
`π^★¬ = ¬π^★`, which fails in the model of Lemma 2.4 (`lemma_3_2_model_false`). -/
theorem cor_lemma_3_2 (gc : GaloisConnection l u) (hsec : ∀ T, l (u T) = T)
    (hneg : ∀ x, l xᶜ = (l x)ᶜ) {P : β} {P' T' : α} (h : u P ≤ P') (hT : T' ≤ P'ᶜ) : l T' ≤ Pᶜ :=
  lemma_3_2 gc hneg (arrow_A'_to_A gc hsec h) hT

/-- **Remark p. 55**: the theories that imply `P` (`T ≤ P`) form a cosheaf over `~A'_strict` for `π_★`:
`T ≤ P` gives `π_★T ≤ π_★P = P'`. -/
theorem remark_p55 (gc : GaloisConnection l u) {P T : β} (h : T ≤ P) : u T ≤ u P :=
  gc.monotone_u h

/-- `π_★ ⊥ = ⊥` iff `π^★` reflects `⊥`. -/
theorem u_bot_iff (gc : GaloisConnection l u) : u ⊥ = ⊥ ↔ ∀ x, l x = ⊥ → x = ⊥ :=
  ⟨fun h _ hx => le_bot_iff.1 (h ▸ gc.le_u hx.le), fun h => le_bot_iff.1 (h _ (le_bot_iff.1
    (gc.l_u_le ⊥)) ▸ le_rfl)⟩

/-- **Lemma 3.3**: along `~A'_strict` (`P' = π_★P`), `π_★` maps `A_P` into `A_{P'}` and theories excluding
`P` to theories excluding `P'`, provided `π_★ ⊥ = ⊥`. -/
theorem lemma_3_3 (gc : GaloisConnection l u) (hbot : u ⊥ = ⊥) {P Q T : β} :
    (P ≤ Q → u P ≤ u Q) ∧ (T ≤ Pᶜ → u T ≤ (u P)ᶜ) := by
  refine ⟨fun h => gc.monotone_u h, fun h => le_compl_iff_disjoint_right.2 ?_⟩
  rw [disjoint_iff, ← gc.u_inf, ← hbot]
  exact congrArg u (disjoint_iff.1 (le_compl_iff_disjoint_right.1 h))

/-- The hypothesis `π_★ ⊥ = ⊥` of Lemma 3.3 is not implied by (2.24), (2.30) and `π^★` Heyting:
`π^★ = fst : Bool × Bool → Bool`, `π_★ b = (b, ⊤)`. -/
theorem lemma_3_3_needs_bot :
    GaloisConnection (Prod.fst : Bool × Bool → Bool) (fun b => (b, ⊤)) ∧
      (∀ b : Bool, ((b, ⊤) : Bool × Bool).1 = b) ∧
      ¬ ((⊥ : Bool) ≤ ⊥ᶜ → ((⊥, ⊤) : Bool × Bool) ≤ ((⊥, ⊤) : Bool × Bool)ᶜ) :=
  ⟨fun x b => by simp [Prod.le_def], fun _ => rfl, by decide⟩

/-- Auxiliary (not in the paper): `π_★(π^★Q ⇒ T') = Q ⇒ π_★T'`, from `π^★ ⊣ π_★` and `π^★(x ∧ y) = π^★x ∧ π^★y`. -/
theorem frobenius (gc : GaloisConnection l u) (hinf : ∀ x y, l (x ⊓ y) = l x ⊓ l y) (Q : α)
    (T : β) : u (l Q ⇨ T) = Q ⇨ u T :=
  le_antisymm
    (le_himp_iff.2 (gc.le_u (by rw [hinf]; exact le_himp_iff.1 (gc.l_u_le _))))
    (gc.le_u (le_himp_iff.2 (by rw [← hinf]; exact gc.l_le (le_himp_iff.1 le_rfl))))

/-- **(3.16)**: `(π^★Q').T = π^★[Q'.π_★T]`, under the strong hypothesis (2.30). -/
theorem eq_3_16 (hsec : ∀ T, l (u T) = T) (hhimp : ∀ x y, l (x ⇨ y) = l x ⇨ l y) (Q' : α)
    (T : β) : Semantic.cond T (l Q') = l (Semantic.cond (u T) Q') := by
  rw [Semantic.cond, Semantic.cond, hhimp, hsec]

/-- **Lemma 3.4** (3.52), the naturality step: `π^★[π_★π^★P₀ ⇒ T'] = π^★P₀ ⇒ π^★T'`, under (2.30). -/
theorem lemma_3_4 (hsec : ∀ T, l (u T) = T) (hhimp : ∀ x y, l (x ⇨ y) = l x ⇨ l y) (P₀ : β)
    (T' : α) : l (u P₀ ⇨ T') = P₀ ⇨ l T' := by
  rw [hhimp, hsec]

/-- **Thm 3.1** (p. 55): with `[Φ'_★φ](T') = φ(π^★T')`, the action of `π_★Q` on `Φ'_★φ` is the transport
of the action of `Q` on `φ`: `φ(π^★(T' | π_★Q)) = φ((π^★T') | Q)`. This is the paper's chain
`φ[π^★(π_★Q ⇒ T')] = φ[π^★π_★Q ⇒ π^★T'] = φ[Q ⇒ π^★T']`. -/
theorem thm_3_1 {γ : Type*} (hsec : ∀ T, l (u T) = T) (hhimp : ∀ x y, l (x ⇨ y) = l x ⇨ l y)
    (φ : β → γ) (Q : β) (T' : α) :
    φ (l (Semantic.cond T' (u Q))) = φ (Semantic.cond (l T') Q) :=
  congrArg φ (lemma_3_4 hsec hhimp Q T')

/-- Thm 3.1's identity holds in the model of Lemma 2.4 (`λ = f(−)`, `τ' = f⁻¹(−)`, `f` surjective),
although the image is not a Heyting morphism there. -/
theorem thm_3_1_model {X' X : Type*} {f : X' → X} (hf : Function.Surjective f) (Q : Set X)
    (T' : Set X') : f '' (f ⁻¹' Q ⇨ T') = Q ⇨ f '' T' := by
  simp only [himp_eq, Set.sup_eq_union, Set.image_union, ← Set.preimage_compl,
    Set.image_preimage_eq _ hf]

/-- **Hypothesis gap, Lemma 3.2 / Prop 3.3**: in the model of Lemma 2.4 (`f : Bool ↠ Unit`), take
`P' = {true}`, `T' = {false}` (which excludes `P'`) and `P = univ ≤ λP'`. Then `λT' = univ` does **not**
exclude `P`. -/
theorem lemma_3_2_model_false :
    let f : Bool → Unit := fun _ => ()
    (Set.univ : Set Unit) ⊆ f '' {true} ∧ ({false} : Set Bool) ⊆ ({true} : Set Bool)ᶜ ∧
      ¬ f '' {false} ⊆ (Set.univ : Set Unit)ᶜ := by
  intro f
  refine ⟨fun x _ => ⟨true, rfl, rfl⟩, by simp, fun h => ?_⟩
  exact (h ⟨false, rfl, rfl⟩) trivial

/-- **Hypothesis gap, (3.16)**: in the same model, `(π^★Q').T ≠ π^★[Q'.π_★T]` for `Q' = {true}`,
`T = ∅`. -/
theorem eq_3_16_model_false :
    let f : Bool → Unit := fun _ => ()
    f '' {true} ⇨ (∅ : Set Unit) ≠ f '' ({true} ⇨ f ⁻¹' (∅ : Set Unit)) := by
  intro f h
  have h1 : (() : Unit) ∈ f '' ({true} ⇨ f ⁻¹' (∅ : Set Unit)) := ⟨false, by simp [himp_eq], rfl⟩
  rw [← h] at h1
  simp [himp_eq, f] at h1

/-! ## Genuine instances: the hypotheses of §3 derived from a topos, not assumed -/

/-- Any order isomorphism between Heyting algebras satisfies all the hypotheses used in §3:
(2.24), (2.30), `π^★` preserving `⇒` and `¬`, and `π_★ ⊥ = ⊥`. -/
theorem standard_of_orderIso (e : α ≃o β) :
    GaloisConnection e e.symm ∧ (∀ T, e (e.symm T) = T) ∧ (∀ x y, e (x ⇨ y) = e x ⇨ e y) ∧
      (∀ x, e xᶜ = (e x)ᶜ) ∧ e.symm ⊥ = ⊥ :=
  ⟨e.to_galoisConnection, e.apply_symm_apply, fun x y => map_himp e x y, fun x => map_compl e x,
    map_bot e.symm⟩

/-- **The strong standard hypothesis holds for group fibrations.** For a homomorphism `φ : G' → G` and a
`G'`-set `X'`, the transfer `λ = f★ : Sub(X') → Sub(G ×_{G'} X')` of Lemma 2.2 satisfies every
hypothesis of §3. Hence Lemmas 3.1–3.4, Prop 3.3, Thm 3.1 and (3.16) hold unconditionally for the
logics of group (equivariant) layers. This is derived from the topos, not assumed. -/
theorem standard_groups {G G' : Type*} [Group G] [Group G'] (φ : G' →* G) (X' : Type*)
    [MulAction G' X'] :
    let e := Invariance.lemma_2_2 φ X'
    GaloisConnection e e.symm ∧ (∀ T, e (e.symm T) = T) ∧ (∀ x y, e (x ⇨ y) = e x ⇨ e y) ∧
      (∀ x, e xᶜ = (e x)ᶜ) ∧ e.symm ⊥ = ⊥ :=
  standard_of_orderIso _

/-- Thm 3.1 for an equivariant layer, with no extra hypothesis. -/
theorem thm_3_1_groups {G G' γ : Type*} [Group G] [Group G'] (φ : G' →* G) (X' : Type*)
    [MulAction G' X'] (ψ : _ → γ) (Q : Invariance.invariantSets G (Invariance.Ind φ X'))
    (T' : Invariance.invariantSetsVia G' (MonoidHom.id G') X') :
    ψ (Invariance.lemma_2_2 φ X' (Semantic.cond T' ((Invariance.lemma_2_2 φ X').symm Q))) =
      ψ (Semantic.cond (Invariance.lemma_2_2 φ X' T') Q) :=
  thm_3_1 (fun T => (Invariance.lemma_2_2 φ X').apply_symm_apply T)
    (fun x y => map_himp (Invariance.lemma_2_2 φ X') x y) ψ Q T'

end Propagation
