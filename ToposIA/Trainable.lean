/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Learning

/-!
# A trainable loss built from the weights of the network

`ToposIA.Learning` shows that the QLL loss built from soft states is smooth in any parameters on
which the soft states depend smoothly. Here those soft states are built from the network itself:

* `fwd_contDiff`: **the forward pass is `C^m` in all the weights jointly** when every layer map is
  `C^m` (by well-founded induction on the network; BB's Lemma 1.1, `lemma_1_1`, is the derivative in
  one layer's weights). For ReLU networks the layer maps are only continuous: take `m = 0`, and the
  loss is continuous, not differentiable;
* `softAssign`, `softAssign_contDiff`: soft states by a softmax of scores, smooth when the scores
  are;
* `network_loss_contDiff`: **for any network with `C^m` layer maps, any finite dataset (each sample
  entering the input layers, as in BB §1.4), any point `y` and any `C^m` scores on the activities of
  `y` (e.g. `−β ‖x − μ_c‖²` for centroids `μ_c`), the loss "`y` decides `P`" is `C^m` in the
  weights.**

The absorbed forward pass `fwd (F ω)` is the run of `ω` in the functioning presheaf (`run_eq_fwd`),
so the scores are computed from the same activities whose kernels are the states of `y`
(`states_layer_fwd`).

On hard assignments the soft atoms are the mixing atoms of the states of `y` (`softAtoms_hard`),
whose QLL formula is true iff `y` decides `P` (`decided_iff_semB`). That the softmax tends to the
hard assignment as the scores sharpen is not formalized here.
-/

open Real

namespace Γ

variable {G : Γ} {E : G.V → Type} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  {W : G.V → Type} [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] {m : WithTop ℕ∞}

/-- **The forward pass is smooth in all the weights.** -/
theorem fwd_contDiff (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
    (hf : ∀ b, ContDiff ℝ m fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) => f b p.1 p.2)
    (n : G.V) :
    ContDiff ℝ m fun w : (∀ b, W b) => fwd f w n := by
  induction n using G.wf.induction with
  | _ n ih =>
    have h : (fun w : (∀ b, W b) => fwd f w n) = fun w => f n (w n) (fun b' => fwd f w b'.1) :=
      funext fun w => fwd_eq f w n
    rw [h]
    exact (hf n).comp (((ContinuousLinearMap.proj (R := ℝ) (φ := W) n).contDiff).prodMk
      (contDiff_pi.2 fun b' => ih b'.1 b'.2))

/-- Soft states: a softmax of scores. -/
noncomputable def softAssign {Θ Ω : Type*} {K : ℕ} (score : Fin K → Ω → Θ → ℝ) :
    Θ → Ω → Fin K → ℝ :=
  fun θ ω c => exp (score c ω θ) / ∑ c', exp (score c' ω θ)

lemma softAssign_contDiff {Θ Ω : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {K : ℕ}
    {score : Fin K → Ω → Θ → ℝ} (hs : ∀ c ω, ContDiff ℝ m (score c ω)) (ω : Ω) (c : Fin K) :
    ContDiff ℝ m fun θ => softAssign score θ ω c :=
  (hs c ω).exp.div (ContDiff.sum fun c' _ => (hs c' ω).exp) fun _ =>
    (Finset.sum_pos (fun _ _ => exp_pos _) ⟨c, Finset.mem_univ _⟩).ne'

/-- **The loss "`y` decides `P`" is smooth in the weights of the network.** Each sample `ω` enters
through the layer maps `F ω` (BB §1.4: the input data are absorbed into the maps of the input
layers); the soft states of `y` are a softmax of smooth scores `σ c` of the activity of `y`. -/
theorem network_loss_contDiff {Ω : Type*} [Fintype Ω] {K : ℕ}
    (F : Ω → ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
    (hF : ∀ ω b, ContDiff ℝ m fun p : W b × (∀ b' : {b' // G.adj b' b}, E b'.1) => F ω b p.1 p.2)
    (y : G.V) (σ : Fin K → E y → ℝ) (hσ : ∀ c, ContDiff ℝ m (σ c)) (P : Set Ω) (p : ℝ)
    (φ : QLL.Formula K) :
    ContDiff ℝ m fun w : (∀ b, W b) =>
      QLL.semP p (softAtoms (softAssign (fun c ω w => σ c (fwd (F ω) w y)) w) P) φ :=
  loss_contDiff _ (softAssign_contDiff fun c ω => (hσ c).comp (fwd_contDiff (F ω) (hF ω) y)) P p φ

end Γ
