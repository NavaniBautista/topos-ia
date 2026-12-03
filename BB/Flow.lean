/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Backprop

/-!
# Belfiore–Bennequin §1.4, Theorem 1.1: backpropagation is a flow of natural transformations of `W`

**Reading** (p. 11 and p. 14). `W` is the presheaf of weights: `W(x) = ∏_{y ∈ Γ_x} W_y`, where `Γ_x`
are the layers downstream of `x` (reachable from `x`), and the restrictions are projections. The
backpropagation step is computed "from collections of singletons in X". That is, the activities are
frozen at a section `ξ` of `X^w`, the singleton of the functioning. Then:

* `jacξ_congr`: the frozen Jacobian along a path `γ` from `a` depends only on the weights of layers
  reachable from `a`. This is the locality of backpropagation.
* `jacξ_eq`: at `ξ = ξ(w₀)` the frozen Jacobians are the Jacobians of Lemma 1.1. So the frozen
  gradient is the true gradient (`Γ.lemma_1_1`).
* **Thm 1.1** (`thm_1_1`): the frozen backpropagation step `T_x(w)_a = w_a − η·S(dF_a(w))` (`S` a
  metric, `dF_a` the linear form of (1.10) composed with `F_★`) is a **natural endomorphism of `W`**:
  restricting then stepping equals stepping then restricting. Composites of natural transformations
  are natural, so a sequence of steps, each with its own singleton `ξ_m`, is a flow of natural
  transformations.

The singleton is essential. If the activities are recomputed from all the weights, the step at `x`
depends on the weights upstream of `x` and is not natural. This is tested on a real network in
`topos-experimento/e11_backprop_naturality.py`.
-/

open Relation

namespace Γ

variable {G : Γ} {E : G.V → Type} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  {W : G.V → Type} [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)]
  (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)

/-! ## Frozen linearizations -/

/-- The differential of layer `c` at its own weight `wc` and frozen inputs `ξ_C`. -/
noncomputable def Lξ (ξ : ∀ b, E b) (c : G.V) (wc : W c) :=
  fderiv ℝ (fun p : W c × (∀ b' : {b' // G.adj b' c}, E b'.1) => f c p.1 p.2)
    (wc, fun b' => ξ b'.1)

/-- Frozen `∂_w X_{aA}`. -/
noncomputable def Dwξ (ξ : ∀ b, E b) (a : G.V) (wa : W a) : W a →L[ℝ] E a :=
  (Lξ f ξ a wa).comp (.inl ℝ _ _)

/-- Frozen `DX_{cC} ∘ Dρ_{Cb}`. -/
noncomputable def Dxξ (ξ : ∀ b, E b) {b c : G.V} (e : G.adj b c) (wc : W c) : E b →L[ℝ] E c :=
  (Lξ f ξ c wc).comp ((ContinuousLinearMap.inr ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun b' : {b' // G.adj b' c} => E b'.1) ⟨b, e⟩))

/-- Frozen product of Jacobians along a path; it reads the weights `w`. -/
noncomputable def jacξ (ξ : ∀ b, E b) (w : ∀ b, W b) {a : G.V} : ∀ {b}, G.Pth a b → (E a →L[ℝ] E b)
  | _, .nil => .id ℝ _
  | _, .snoc p e => (Dxξ f ξ e (w _)).comp (jacξ ξ w p)

/-- At the actual functioning `ξ = ξ(w₀)`, the frozen Jacobians are those of Lemma 1.1. -/
theorem jacξ_eq (w₀ : ∀ b, W b) {a b : G.V} (γ : G.Pth a b) :
    jacξ f (fwd f w₀) w₀ γ = jac f w₀ γ := by
  induction γ with
  | nil => rfl
  | snoc p e ih => simp only [jacξ, jac, ih]; rfl

/-- **Locality**: the frozen Jacobian along `γ : a ⇝ b` only reads the weights of layers reachable
from `a`. -/
theorem jacξ_congr (ξ : ∀ b, E b) {w w' : ∀ b, W b} {a : G.V}
    (h : ∀ c, ReflTransGen G.adj a c → w c = w' c) {b : G.V} (γ : G.Pth a b) :
    jacξ f ξ w γ = jacξ f ξ w' γ := by
  induction γ with
  | nil => rfl
  | snoc p e ih =>
    simp only [jacξ]
    rw [ih, h _ ((Pth.snoc p e).reach)]

/-! ## The presheaf `W` and the frozen backpropagation step -/

/-- `Γ_x`: the layers downstream of `x`. -/
def Down (x : G.V) : Set G.V := {y | ReflTransGen G.adj x y}

/-- `W(x) = ∏_{y ∈ Γ_x} W_y`. -/
abbrev Wx (x : G.V) := ∀ y : Down (G := G) x, W y

/-- The restriction `W(x) → W(y)` for `y ∈ Γ_x` (a projection). -/
def resW {x y : G.V} (h : y ∈ Down (G := G) x) (w : Wx (W := W) x) : Wx (W := W) y :=
  fun c => w ⟨c.1, ReflTransGen.trans h c.2⟩

/-- Extend a section of `W(x)` by the default weights `w₀` outside `Γ_x`. -/
noncomputable def ext (w₀ : ∀ b, W b) {x : G.V} (w : Wx (W := W) x) : ∀ b, W b :=
  open Classical in fun b => if h : b ∈ Down (G := G) x then w ⟨b, h⟩ else w₀ b

/-- The frozen gradient (as a linear form) of `F_★ ∘ ξ_n` in the weights of layer `a` (eq. (1.10)
composed with `F_★`). -/
noncomputable def dF (ξ : ∀ b, E b) (n : G.V) (Fstar : E n →L[ℝ] ℝ) (w : ∀ b, W b) (a : G.V) :
    W a →L[ℝ] ℝ :=
  ∑ γ : G.Pth a n, Fstar.comp ((jacξ f ξ w γ).comp (Dwξ f ξ a (w a)))

/-- One frozen backpropagation step on `W(x)`, with metric `S` and learning rate `η`. -/
noncomputable def step (ξ : ∀ b, E b) (n : G.V) (Fstar : E n →L[ℝ] ℝ)
    (S : ∀ b, (W b →L[ℝ] ℝ) → W b) (η : ℝ) (w₀ : ∀ b, W b) (x : G.V) (w : Wx (W := W) x) :
    Wx (W := W) x :=
  fun a => w a - η • S a.1 (dF f ξ n Fstar (ext w₀ w) a.1)

/-- The frozen gradient of layer `a` only depends on `W(a)`. -/
lemma dF_congr (ξ : ∀ b, E b) (n : G.V) (Fstar : E n →L[ℝ] ℝ) {w w' : ∀ b, W b} {a : G.V}
    (h : ∀ c, ReflTransGen G.adj a c → w c = w' c) : dF f ξ n Fstar w a = dF f ξ n Fstar w' a := by
  simp only [dF, h a ReflTransGen.refl, jacξ_congr f ξ h]

/-- **Theorem 1.1** (p. 14): the frozen backpropagation step is a natural endomorphism of the presheaf
`W`. For `y ∈ Γ_x`, restricting to `W(y)` then stepping equals stepping then restricting. -/
theorem thm_1_1 (ξ : ∀ b, E b) (n : G.V) (Fstar : E n →L[ℝ] ℝ) (S : ∀ b, (W b →L[ℝ] ℝ) → W b)
    (η : ℝ) (w₀ : ∀ b, W b) {x y : G.V} (hxy : y ∈ Down (G := G) x) (w : Wx (W := W) x) :
    resW hxy (step f ξ n Fstar S η w₀ x w) = step f ξ n Fstar S η w₀ y (resW hxy w) := by
  funext a
  simp only [step, resW]
  congr 3
  refine dF_congr f ξ n Fstar fun c hc => ?_
  have hcy : c ∈ Down (G := G) y := ReflTransGen.trans a.2 hc
  have hcx : c ∈ Down (G := G) x := ReflTransGen.trans hxy hcy
  simp only [ext, dif_pos hcx, dif_pos hcy]
  rfl

/-- … and the frozen gradient at the true functioning is the true derivative of Lemma 1.1:
`dF_a(w₀) = F_★ ∘ dξ_n/dw_a`. -/
theorem dF_eq (w₀ : ∀ b, W b) (n : G.V) (Fstar : E n →L[ℝ] ℝ) (a : G.V) :
    dF f (fwd f w₀) n Fstar w₀ a = Fstar.comp (∑ γ : G.Pth a n, (jac f w₀ γ).comp (Dw f w₀ a)) := by
  ext v
  simp only [dF, jacξ_eq, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  rfl

end Γ
