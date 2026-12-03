/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Cusp

/-!
# Belfiore–Bennequin §4.4, Theorem 4.1: stability of each neuron (partial)

Thm 4.1 (p. 103) says that the layer map `X^w` is not structurally stable, but each coordinate (each
neuron) is. The paper's justification rests on the Whitney–Thom–Malgrange–Mather theory of universal
unfoldings, which is not in Mathlib. What is formalized here is its precise one-variable content for
the cusp model `P_{u,v}(z) = z³ + uz + v` of (4.21)/(4.25):

* `thm_4_1_unfolding`: (4.27) for polynomial deformations. Every cubic deformation
  `z³ + az² + bz + c` of `z³` is the member `ζ³ + uζ + v` of the cusp family after the translation
  `ζ = z + a/3` (Tschirnhaus). So the family `(u, v)` is universal among cubic deformations.
* `thm_4_1_stable`: "if `u` does not change sign, the dynamic of the neuron is stable". For `u ≠ 0`
  the number of critical points of `P_{u,v}` is locally constant in `u`.
* `thm_4_1_unstable`: at the catastrophe point `u = 0`, every neighbourhood contains parameters with
  0 and with 2 critical points. The critical structure is not stable there.

* `whitney_cusp`: Whitney's local analysis of the gathered surface `(z, u) ↦ (z³ + uz, u)`. Its
  singular set is `u = -3z²`; every point of it is a fold except the origin, which is a cusp.

**Declared limit** (plan, phase 4; also in `FIDELITY.md`). Not formalized, and out of reach of Mathlib:
* (4.27) for an arbitrary smooth `F` (Malgrange's preparation theorem; here only cubic deformations);
* the structural stability of (4.28) (Whitney's theorem, which needs the Whitney `C^∞` topology and the
  action of diffeomorphisms of source and target);
* the instability of the product (4.29), that is of the layer `X^w` (Mather's infinitesimal criterion);
* the passage from the non-linear model (4.21) to the polynomial one "by diffeomorphism".
Mathlib has neither smooth germs with the preparation theorem nor that topology; formalizing them would
be a separate project, of months.
-/

namespace Cusp

/-- **Thm 4.1, (4.27) for cubic deformations**: `z³ + az² + bz + c = ζ³ + uζ + v` with `ζ = z + a/3`,
`u = b - a²/3` and `v = c - ab/3 + 2a³/27`. -/
theorem thm_4_1_unfolding (a b c z : ℝ) :
    z ^ 3 + a * z ^ 2 + b * z + c =
      P (b - a ^ 2 / 3) (c - a * b / 3 + 2 * a ^ 3 / 27) (z + a / 3) := by
  unfold P; ring

/-- Number of critical points of the neuron with parameter `u`. -/
noncomputable def ncrit (u : ℝ) : ℕ := {z : ℝ | deriv (P u 0) z = 0}.ncard

lemma ncrit_eq (u : ℝ) : ncrit u = if u < 0 then 2 else if u = 0 then 1 else 0 := ncard_crit u 0

/-- **Thm 4.1, stability of a neuron**: away from `u = 0` the critical structure is locally constant. -/
theorem thm_4_1_stable {u : ℝ} (hu : u ≠ 0) : ∃ ε > 0, ∀ u', |u' - u| < ε → ncrit u' = ncrit u := by
  refine ⟨|u|, abs_pos.2 hu, fun u' h => ?_⟩
  rw [ncrit_eq, ncrit_eq]
  rcases lt_or_gt_of_ne hu with hu | hu
  · have : u' < 0 := by rw [abs_lt] at h; rw [abs_of_neg hu] at h; linarith
    simp [hu, this]
  · have : 0 < u' := by rw [abs_lt] at h; rw [abs_of_pos hu] at h; linarith
    simp [hu.not_gt, hu.ne', this.not_gt, this.ne']

/-- **Thm 4.1, instability at the catastrophe point**: every neighbourhood of `u = 0` contains
parameters with 2 and with 0 critical points. -/
theorem thm_4_1_unstable {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂, |u₁| < ε ∧ |u₂| < ε ∧ ncrit u₁ = 2 ∧ ncrit u₂ = 0 := by
  refine ⟨-(ε / 2), ε / 2, by rw [abs_neg, abs_of_pos (by positivity)]; linarith,
    by rw [abs_of_pos (by positivity)]; linarith, ?_, ?_⟩
  · rw [ncrit_eq, if_pos (by linarith)]
  · rw [ncrit_eq, if_neg (by linarith), if_neg (by linarith)]

/-! ## Whitney's analysis of the gathered surface `(z, u) ↦ (z³ + uz, u)` -/

/-- The cusp map of the plane `(z, u) ↦ (P_u(z), u)` of (4.28). -/
def cuspMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1 ^ 3 + p.2 * p.1, p.2)

/-- Its Jacobian determinant is `3z² + u`. -/
lemma cuspMap_jac (z u : ℝ) :
    Matrix.det !![3 * z ^ 2 + u, z; (0 : ℝ), 1] = 3 * z ^ 2 + u := by
  simp [Matrix.det_fin_two]

/-- **Whitney (p. 104)**: the singular set of the cusp map is the parabola `u = -3z²`. At a singular
point the kernel of the Jacobian is `∂_z`, and the tangent of the singular curve is `(1, -6z)`. The
kernel is transverse to the singular curve (a **fold**) iff `z ≠ 0`; at the origin it is tangent (the
**cusp**). So the only singularities are folds and one cusp, Whitney's stable normal forms. -/
theorem whitney_cusp (z : ℝ) :
    let u := -3 * z ^ 2
    (3 * z ^ 2 + u = 0) ∧
      (Matrix.mulVec !![3 * z ^ 2 + u, z; (0 : ℝ), 1] ![1, 0] = 0) ∧
      ((Matrix.det !![(1 : ℝ), 1; 0, -6 * z] ≠ 0) ↔ z ≠ 0) := by
  intro u
  refine ⟨by ring, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]

end Cusp
