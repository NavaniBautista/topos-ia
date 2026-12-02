/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Site
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Belfiore–Bennequin §1.4: backpropagation (Lemma 1.1)

The network is a finite directed acyclic graph `Γ` (as in `ToposIA.Site`). Each layer `b` has a
space of states `X_b` and a space of weights `W_b` (finite-dimensional normed spaces; the paper
asks for smooth manifolds). Its smooth dynamics
`f_b : W_b × ∏_{b' → b} X_{b'} → X_b` reads the incoming layers. The input data `ξ₀` are fixed and
absorbed into the `f_b` of the input layers.

* `fwd`: the feed-forward functioning `ξ(w)`, defined by well-founded recursion on `Γ`.
* `Pth a b`: the directed paths `γ_a` of `Γ` from `a` to `b` (the set `Ω_a` of the paper). There
  are finitely many (`Pth.finite`).
* `jac γ`: the product of the partial Jacobians `DX^{w₀}_{b_k B_k} ∘ Dρ_{B_k b_{k-1}}` along `γ`.
  Here `Dρ` is the inclusion of the factor `X_{b_{k-1}}` into the product `X_{B_k}`.
* **Lemma 1.1** (`lemma_1_1`, eq. (1.10)): `dξ_n(δw_a) = Σ_{γ ∈ Ω_a} jac γ (∂_w X^w_{aA} δw_a)`.
* (1.3): `dF(δw) = F_★ dξ_n(δw)` for an energy `F` (`backprop`).

Theorem 1.1 ("backpropagation is a flow of natural transformations of W") is not a precise
mathematical statement in the paper and is not formalized.
-/

open Relation

namespace Γ

variable (G : Γ)

/-- The edges of an acyclic graph are well founded (recursion from the inputs). -/
lemma wf : WellFounded fun b' b : G.V => G.adj b' b := by
  have : IsTrans G.V (TransGen G.adj) := ⟨fun _ _ _ => TransGen.trans⟩
  have : Std.Irrefl (TransGen G.adj) := ⟨fun x h => by
    obtain ⟨c, e, hc⟩ := TransGen.head'_iff.1 h
    exact G.no_loop x (G.directed _ _ (.single e) hc ▸ e)⟩
  exact Subrelation.wf (fun h => TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl _)

/-- Directed paths in `Γ` from `a`. -/
inductive Pth (a : G.V) : G.V → Type
  | nil : Pth a a
  | snoc {b c : G.V} : Pth a b → G.adj b c → Pth a c

variable {G}

/-- A path is either empty or a path followed by a last edge. -/
def Pth.equiv (a b : G.V) :
    G.Pth a b ≃ PLift (a = b) ⊕ Σ b' : {b' // G.adj b' b}, G.Pth a b'.1 where
  toFun
    | .nil => .inl ⟨rfl⟩
    | .snoc p e => .inr ⟨⟨_, e⟩, p⟩
  invFun
    | .inl ⟨h⟩ => h ▸ .nil
    | .inr ⟨⟨_, e⟩, p⟩ => .snoc p e
  left_inv p := by cases p <;> rfl
  right_inv
    | .inl ⟨rfl⟩ => rfl
    | .inr ⟨⟨_, _⟩, _⟩ => rfl

/-- `Ω_a` is finite. -/
instance Pth.finite (a b : G.V) : Finite (G.Pth a b) := by
  induction b using G.wf.induction with
  | _ b ih =>
    have : ∀ b' : {b' // G.adj b' b}, Finite (G.Pth a b'.1) := fun b' => ih b'.1 b'.2
    exact Finite.of_equiv _ (Pth.equiv a b).symm

noncomputable instance (a b : G.V) : Fintype (G.Pth a b) := Fintype.ofFinite _

lemma Pth.reach {a b : G.V} : G.Pth a b → ReflTransGen G.adj a b
  | .nil => .refl
  | .snoc p e => p.reach.tail e

/-- No path leaves `a` and comes back through a predecessor of `a`. -/
lemma Pth.isEmpty_of_adj {a b : G.V} (e : G.adj b a) : IsEmpty (G.Pth a b) :=
  ⟨fun p => G.no_loop a (G.directed _ _ p.reach (.single e) ▸ e)⟩

/-! ## The network and its functioning -/

variable {E : G.V → Type} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  {W : G.V → Type} [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)]
  (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)

/-- The feed-forward functioning `ξ(w)`: `ξ_b = X^{w_b}_b(ξ_{b'}, ξ_{b''}, …)`. -/
noncomputable def fwd (w : ∀ b, W b) : ∀ b, E b :=
  G.wf.fix fun b rec => f b (w b) fun b' => rec b'.1 b'.2

omit [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] in
lemma fwd_eq (w : ∀ b, W b) (b : G.V) : fwd f w b = f b (w b) fun b' => fwd f w b'.1 :=
  G.wf.fix_eq _ _

variable (w₀ : ∀ b, W b)

/-- The point `(w₀_b, ξ_B)` where the layer `b` is linearized. -/
noncomputable def pt (b : G.V) : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) :=
  (w₀ b, fun b' => fwd f w₀ b'.1)

/-- The total differential of the layer `b` at its working point. -/
noncomputable def L (b : G.V) := fderiv ℝ (fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) =>
  f b p.1 p.2) (pt f w₀ b)

/-- `∂_w X^w_{aA}`: the partial derivative of layer `a` in its own weights. -/
noncomputable def Dw (a : G.V) : W a →L[ℝ] E a := (L f w₀ a).comp (.inl ℝ _ _)

/-- `DX^{w₀}_{cC} ∘ Dρ_{Cb}`: the partial derivative of layer `c` in its input `b`. -/
noncomputable def Dx {b c : G.V} (e : G.adj b c) : E b →L[ℝ] E c :=
  (L f w₀ c).comp ((ContinuousLinearMap.inr ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun b' : {b' // G.adj b' c} => E b'.1) ⟨b, e⟩))

/-- The product of the Jacobians along a path (eq. (1.6), differentiated). -/
noncomputable def jac {a : G.V} : ∀ {b}, G.Pth a b → (E a →L[ℝ] E b)
  | _, .nil => .id ℝ _
  | _, .snoc p e => (Dx f w₀ e).comp (jac p)

variable {f}

/-- **Lemma 1.1** (backpropagation formula, eq. (1.10)): varying only the weights `w_a` of layer
`a`, the differential of the state of any layer `n` is the sum over the directed paths
`γ ∈ Ω_a` from `a` to `n` of the products of Jacobians along `γ`. -/
theorem lemma_1_1 (hf : ∀ b, Differentiable ℝ fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) =>
    f b p.1 p.2) (a n : G.V) :
    HasFDerivAt (fun v : W a => fwd f (Function.update w₀ a v) n)
      (∑ γ : G.Pth a n, (jac f w₀ γ).comp (Dw f w₀ a)) (w₀ a) := by
  induction n using G.wf.induction with
  | _ b ih =>
  -- the layer `b` reads its weight and its inputs
  let inner := fun v : W a => (Function.update w₀ a v b, fun b' : {b' // G.adj b' b} =>
    fwd f (Function.update w₀ a v) b'.1)
  have h1 : HasFDerivAt (fun v : W a => Function.update w₀ a v b)
      ((ContinuousLinearMap.proj b).comp (.pi (Pi.single a (.id ℝ (W a))))) (w₀ a) :=
    (hasFDerivAt_apply (𝕜 := ℝ) b (Function.update w₀ a (w₀ a))).comp (w₀ a)
      (hasFDerivAt_update (𝕜 := ℝ) w₀ (w₀ a))
  have h2 : HasFDerivAt (fun (v : W a) (b' : {b' // G.adj b' b}) =>
        fwd f (Function.update w₀ a v) b'.1)
      (.pi fun b' : {b' // G.adj b' b} => ∑ γ : G.Pth a b'.1, (jac f w₀ γ).comp (Dw f w₀ a))
      (w₀ a) :=
    hasFDerivAt_pi.2 fun b' => ih b'.1 b'.2
  have hinner : HasFDerivAt inner _ (w₀ a) := h1.prodMk h2
  have hpt : inner (w₀ a) = pt f w₀ b := by simp [inner, pt, Function.update_eq_self]
  have hL : HasFDerivAt (fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) => f b p.1 p.2)
      (L f w₀ b) (inner (w₀ a)) := by rw [hpt]; exact (hf b _).hasFDerivAt
  have key := hL.comp (w₀ a) hinner
  rw [show (fun v : W a => fwd f (Function.update w₀ a v) b) =
      (fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) => f b p.1 p.2) ∘ inner from
    funext fun v => fwd_eq f _ b]
  convert key using 1
  -- the algebra: split the paths into the empty one and those through a last edge
  ext δ
  rw [Fintype.sum_equiv (Pth.equiv a b) _
      (Sum.elim (fun h : PLift (a = b) => (jac f w₀ ((Pth.equiv a b).symm (.inl h))).comp
        (Dw f w₀ a))
        (fun s => (jac f w₀ ((Pth.equiv a b).symm (.inr s))).comp (Dw f w₀ a)))
      (fun γ => by rcases h : Pth.equiv a b γ with h' | s <;>
        simp only [Sum.elim_inl, Sum.elim_inr] <;> rw [← h, Equiv.symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  have hsplit : ∀ (u : W b) (y : ∀ b' : {b' // G.adj b' b}, E b'.1),
      L f w₀ b (u, y) = L f w₀ b (u, 0) + ∑ b', Dx f w₀ b'.2 (y b') := by
    intro u y
    have e1 : (u, y) = (u, 0) + ∑ b', ((0 : W b), Pi.single b' (y b')) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, Finset.univ_sum_single])
    rw [e1, map_add, map_sum]; rfl
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  rw [hsplit]
  congr 1
  · rcases eq_or_ne a b with rfl | hab
    · rw [Fintype.sum_subsingleton _ ⟨rfl⟩]
      simp [jac, Dw, Pth.equiv]
    · have : IsEmpty (PLift (a = b)) := ⟨fun h => hab h.down⟩
      rw [Fintype.sum_empty]
      simp only [Pi.single_eq_of_ne' hab, zero_apply]
      exact (map_zero (L f w₀ b)).symm
  · refine Finset.sum_congr rfl fun b' _ => ?_
    rw [ContinuousLinearMap.pi_apply, sum_apply, map_sum]; rfl

/-- (1.2)–(1.3): for an energy `F` on the output layer, `dF(δw_a) = F_★ dξ_n(δw_a)`; composed
with a metric this gives the backpropagation vector field. -/
theorem backprop (hf : ∀ b, Differentiable ℝ fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) =>
    f b p.1 p.2) (a n : G.V) {F : E n → ℝ} (hF : DifferentiableAt ℝ F (fwd f w₀ n)) :
    HasFDerivAt (fun v : W a => F (fwd f (Function.update w₀ a v) n))
      ((fderiv ℝ F (fwd f w₀ n)).comp (∑ γ : G.Pth a n, (jac f w₀ γ).comp (Dw f w₀ a))) (w₀ a) := by
  have h := lemma_1_1 w₀ hf a n
  have hF' : HasFDerivAt F (fderiv ℝ F (fwd f w₀ n)) (fwd f (Function.update w₀ a (w₀ a)) n) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact hF'.comp (w₀ a) h

end Γ
