import Mathlib

/-!
# Backpropagation is a contravariant functor: the vector-Jacobian product

Blondel–Roulet, *The Elements of Differentiable Programming* (arXiv:2403.14606), **Prop 2.5** and
**chap. 8**. For `f : E → F` differentiable at `x`, the vector-Jacobian product (VJP) is the adjoint of the
derivative, `VJP f x = (Df(x))† : F →L E`. It satisfies `⟪VJP f x u, v⟫ = ⟪u, Df(x) v⟫`. Reverse-mode
autodiff composes VJPs in the reverse order:

* `vjp_id`: `VJP id = id`;
* `vjp_comp`: `VJP (g ∘ f) x = VJP f x ∘ VJP g (f x)` (**contravariant functoriality**, the chain rule
  backwards);
* `vjp_run`: for a whole chain of layers, the VJP of the network is the **backward pass** `vjpChain`: the
  layer VJPs in reverse order, each at its forward-pass input;
* `gradient_comp` (Blondel Prop 2.3/2.5): `∇(ℓ ∘ f)(x) = VJP f x (∇ℓ(f x))`. Backpropagation sends the
  gradient of the loss at the output back through the VJP.

This is the clean, functorial form of BB Thm 1.1 / Lemma 1.1 (`Flow.lean`, `Backprop.lean`): there the
path-sum formula is the coordinate expansion of the composite VJP. All spaces are real inner product
spaces, complete so that the adjoint exists.
-/

open InnerProductSpace ContinuousLinearMap

namespace VJP

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The vector-Jacobian product `(Df(x))†`. -/
noncomputable def vjp (f : E → F) (x : E) : F →L[ℝ] E := ContinuousLinearMap.adjoint (fderiv ℝ f x)

/-- **Blondel Prop 2.5**: the VJP is the adjoint of the JVP, `⟪VJP f x u, v⟫ = ⟪u, Df(x) v⟫`. -/
theorem vjp_inner (f : E → F) (x : E) (u : F) (v : E) :
    ⟪vjp f x u, v⟫_ℝ = ⟪u, fderiv ℝ f x v⟫_ℝ :=
  adjoint_inner_left _ _ _

/-- `VJP id = id`. -/
theorem vjp_id (x : E) : vjp (id : E → E) x = ContinuousLinearMap.id ℝ E := by
  rw [vjp, fderiv_id]; exact ContinuousLinearMap.adjoint_id

/-- **Reverse-mode chain rule (contravariant functoriality)**: `VJP (g ∘ f) x = VJP f x ∘ VJP g (f x)`. -/
theorem vjp_comp {f : E → F} {g : F → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) : vjp (g ∘ f) x = vjp f x ∘L vjp g (f x) := by
  simp only [vjp, fderiv_comp x hg hf, adjoint_comp]

/-- Forward pass through a chain of layers `f₁, …, f_K` (applied in this order). -/
def run : List (E → E) → E → E
  | [], x => x
  | f :: fs, x => run fs (f x)

/-- Each layer is differentiable at its forward-pass input. -/
def DiffAlong : List (E → E) → E → Prop
  | [], _ => True
  | f :: fs, x => DifferentiableAt ℝ f x ∧ DiffAlong fs (f x)

/-- The backward pass: the layer VJPs composed **in reverse order**, each at its forward-pass input. -/
noncomputable def vjpChain : List (E → E) → E → (E →L[ℝ] E)
  | [], _ => ContinuousLinearMap.id ℝ E
  | f :: fs, x => vjp f x ∘L vjpChain fs (f x)

omit [CompleteSpace E] in
lemma differentiableAt_run : ∀ (fs : List (E → E)) (x : E), DiffAlong fs x →
    DifferentiableAt ℝ (run fs) x
  | [], _, _ => differentiableAt_id
  | f :: fs, x, ⟨hf, h⟩ => (differentiableAt_run fs (f x) h).comp x hf

/-- **Backpropagation through a chain is the backward pass**: `VJP (f_K ∘ … ∘ f₁) x` equals the
composite of the layer VJPs in reverse order, along the forward pass. -/
theorem vjp_run : ∀ (fs : List (E → E)) (x : E), DiffAlong fs x → vjp (run fs) x = vjpChain fs x
  | [], x, _ => vjp_id x
  | f :: fs, x, ⟨hf, h⟩ => by
    have e : run (f :: fs) = run fs ∘ f := rfl
    rw [e, vjp_comp hf (differentiableAt_run fs (f x) h), vjp_run fs (f x) h]; rfl

/-- **Backpropagation of the gradient** (Blondel Prop 2.3 with 2.5): `∇(ℓ ∘ f)(x) = VJP f x (∇ℓ(f x))`. -/
theorem gradient_comp {f : E → F} {ℓ : F → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hℓ : DifferentiableAt ℝ ℓ (f x)) : gradient (ℓ ∘ f) x = vjp f x (gradient ℓ (f x)) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [vjp_inner]
  simp only [gradient, toDual_symm_apply, fderiv_comp x hℓ hf, ContinuousLinearMap.comp_apply]

/-! ## Bridge with the linear-form formulation of `Backprop.lean` / `Flow.lean`

BB's backpropagation (Lemma 1.1, eq. (1.10)) is written with **linear forms**: the gradient at a layer is
`F★ ∘ J`, the output form composed with the Jacobian along the path. Its functoriality holds in any normed
space (`backward_form_comp`), and in an inner product space the VJP is exactly the Riesz representative of
that form (`toDual_vjp`), so the two formulations agree. -/

omit [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ F] [CompleteSpace F]
  [InnerProductSpace ℝ G] [CompleteSpace G] in
/-- **Backward pass with linear forms** (any normed spaces): `L ∘ D(g ∘ f)(x) = (L ∘ Dg(f x)) ∘ Df(x)`. -/
theorem backward_form_comp [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] {f : E → F} {g : F → G}
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (L : G →L[ℝ] ℝ) :
    L.comp (fderiv ℝ (g ∘ f) x) = (L.comp (fderiv ℝ g (f x))).comp (fderiv ℝ f x) := by
  rw [fderiv_comp x hg hf]; rfl

/-- **The VJP is the Riesz representative of the backward linear form**: `toDual (VJP f x u) = ⟪u, ·⟫ ∘ Df(x)`. -/
theorem toDual_vjp (f : E → F) (x : E) (u : F) :
    toDual ℝ E (vjp f x u) = (toDual ℝ F u).comp (fderiv ℝ f x) := by
  ext v
  rw [toDual_apply_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply, vjp_inner]

end VJP
