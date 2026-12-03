/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Thom's cusp in the memory cells of Belfiore–Bennequin (arXiv:2106.14587v3, §4.3–4.4)

The cell (4.21) sends each neuron through the universal unfolding of `z³` (4.25),
`P_{u,v}(z) = z³ + u z + v`, where `u, v` are driven by the new input and `z = σ(αη)`.
§4.4 reads the dynamics of one neuron off the cusp:

* `ncard_roots` — "depending on u and v, there exist one root or three roots ... the second case
  happens iff 4u³ + 27v² < 0 ... on the discriminant curve Δ two roots collide and disappear
  together for 4u³ + 27v² > 0". The full count: 3 roots inside the cusp, 2 on Δ \ {0}, 1 outside
  or at the catastrophe point 0.
* `strictMono_iff` — "for u > 0 it looks like a linear function, it is monotonic"; exactly the
  regime `u ≥ 0`.
* `ncard_crit` — "for u = 0 the critical points collide": 2, 1, 0 critical points.
* `bistable` — "for u < 0 there exist a unique stable minimum and a unique saddle point".
* `inversions` — "if α is an invertible endomorphism, the set of inversions has a finite number
  of solutions", at most `3^m` for a layer of `m` neurons; `inversions_sharp`: `3^m` is attained.
  (The PDF says "less than 3^m"; the bound is attained, so "less than" means "at most".)
-/

open Set

namespace Cusp

/-- (4.25): the universal unfolding of the singularity `z³`. -/
def P (u v z : ℝ) : ℝ := z ^ 3 + u * z + v

/-- The discriminant curve Δ : `4u³ + 27v² = 0`. -/
def Δ (u v : ℝ) : ℝ := 4 * u ^ 3 + 27 * v ^ 2

/-- The real roots of `P_{u,v}`. -/
def roots (u v : ℝ) : Set ℝ := {z | P u v z = 0}

/-- Vieta: two distinct roots determine the unfolding. -/
lemma vieta {u v a b : ℝ} (ha : P u v a = 0) (hb : P u v b = 0) (hab : a ≠ b) :
    u = -(a ^ 2 + a * b + b ^ 2) ∧ v = a * b * (a + b) := by
  unfold P at ha hb
  obtain rfl : u = -(a ^ 2 + a * b + b ^ 2) :=
    mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination ha - hb)
  exact ⟨rfl, by linear_combination ha⟩

/-- Two distinct roots `a, b` give all of them: `{a, b, -a-b}`. -/
lemma roots_eq {u v a b : ℝ} (ha : P u v a = 0) (hb : P u v b = 0) (hab : a ≠ b) :
    roots u v = {a, b, -a - b} := by
  obtain ⟨rfl, rfl⟩ := vieta ha hb hab
  ext z
  have : P (-(a ^ 2 + a * b + b ^ 2)) (a * b * (a + b)) z = (z - a) * (z - b) * (z - (-a - b)) := by
    unfold P; ring
  simp only [roots, mem_ofPred_eq, this, mul_eq_zero, sub_eq_zero, mem_insert_iff,
    mem_singleton_iff, or_assoc]

lemma neg_sq {u : ℝ} (hu : u < 0) : ∃ s > 0, u = -3 * s ^ 2 :=
  ⟨√(-u / 3), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt] <;> linarith⟩

/-- Far away, `P` has the sign of `z³`. -/
lemma P_pos {u v R : ℝ} (hR : 1 + |u| + |v| ≤ R) : 0 < P u v R ∧ P u v (-R) < 0 := by
  have := abs_nonneg u; have := abs_nonneg v
  have : |u| * R + |v| < R ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hR (by linarith : (0:ℝ) ≤ R)]
  unfold P; constructor <;> nlinarith [le_abs_self u, neg_abs_le u, le_abs_self v, neg_abs_le v]

lemma root_between {u v a b : ℝ} (hab : a ≤ b) (h : P u v a < 0) (h' : 0 < P u v b) :
    ∃ z ∈ Ioo a b, P u v z = 0 :=
  intermediate_value_Ioo hab (by unfold P; fun_prop) ⟨h, h'⟩

lemma root_between' {u v a b : ℝ} (hab : a ≤ b) (h : 0 < P u v a) (h' : P u v b < 0) :
    ∃ z ∈ Ioo a b, P u v z = 0 :=
  intermediate_value_Ioo' hab (by unfold P; fun_prop) ⟨h', h⟩

/-- Inside the cusp: three distinct roots. -/
lemma three_roots {u v : ℝ} (h : Δ u v < 0) : (roots u v).ncard = 3 := by
  unfold Δ at h
  obtain ⟨s, hs, rfl⟩ := neg_sq (u := u) (by nlinarith [sq_nonneg v, sq_nonneg u])
  have hv : |v| < 2 * s ^ 3 := abs_lt_of_sq_lt_sq (by nlinarith) (by positivity)
  have hm : 0 < P (-3 * s ^ 2) v (-s) := by unfold P; nlinarith [neg_abs_le v]
  have hp : P (-3 * s ^ 2) v s < 0 := by unfold P; nlinarith [le_abs_self v]
  have := abs_nonneg (-3 * s ^ 2); have := abs_nonneg v
  obtain ⟨hR, hR'⟩ :=
      P_pos (u := -3 * s ^ 2) (v := v) (R := 1 + |-3 * s ^ 2| + |v| + s) (by linarith)
  obtain ⟨a, ⟨-, ha⟩, ha0⟩ := root_between (by linarith) hR' hm
  obtain ⟨b, ⟨hb, hb'⟩, hb0⟩ := root_between' (by linarith) hm hp
  obtain ⟨c, ⟨hc, -⟩, hc0⟩ := root_between (by linarith) hp hR
  have hr := roots_eq ha0 hb0 (by linarith : a < b).ne
  have hc' : c ∈ ({a, b, -a - b} : Set ℝ) := hr ▸ hc0
  obtain rfl : c = -a - b := by rcases hc' with h | h | h <;> first | exact h | linarith
  exact ncard_eq_three.2 ⟨a, b, _, (by linarith : a < b).ne, (by linarith : a < -a - b).ne,
    (by linarith : b < -a - b).ne, hr⟩

/-- Outside the cusp: one root. -/
lemma one_root {u v : ℝ} (h : 0 < Δ u v) : (roots u v).ncard = 1 := by
  obtain ⟨-, h'⟩ := P_pos (u := u) (v := v) le_rfl
  obtain ⟨r, -, hr⟩ := root_between (by linarith [abs_nonneg u, abs_nonneg v]) h' (P_pos le_rfl).1
  refine ncard_eq_one.2 ⟨r, eq_singleton_iff_unique_mem.2 ⟨hr, fun z hz => by_contra fun hne => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := vieta hz hr hne
  unfold Δ at h; nlinarith [sq_nonneg ((z - r) * (2 * z + r) * (z + 2 * r))]

/-- On Δ away from the origin: a simple root `3v/u` and a double root `-3v/(2u)` — "two roots
collide". At the origin: the triple root `0`. -/
lemma on_Δ {u v : ℝ} (h : Δ u v = 0) : (roots u v).ncard = if u = 0 then 1 else 2 := by
  unfold Δ at h
  split_ifs with hu
  · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := ⟨hu, by subst hu; nlinarith [sq_nonneg v]⟩
    exact ncard_eq_one.2 ⟨0, by ext; simp [roots, P]⟩
  have hv : v ≠ 0 := by rintro rfl; exact hu (by simpa using h)
  have h1 : P u v (3 * v / u) = 0 := by
    rw [show P u v (3 * v / u) = v * (4 * u ^ 3 + 27 * v ^ 2) / u ^ 3
        by unfold P; field_simp; ring, h]
    simp
  have h2 : P u v (-(3 * v) / (2 * u)) = 0 := by
    rw [show P u v (-(3 * v) / (2 * u)) = -v * (4 * u ^ 3 + 27 * v ^ 2) / (8 * u ^ 3) by
      unfold P; field_simp; ring, h]
    simp
  have hne : 3 * v / u ≠ -(3 * v) / (2 * u) := by intro e; field_simp at e; exact hv (by linarith)
  rw [roots_eq h1 h2 hne, show -(3 * v / u) - -(3 * v) / (2 * u) = -(3 * v) / (2 * u) by
    field_simp; ring, insert_eq_of_mem (mem_singleton _), ncard_pair hne]

/-- **The real cusp** (§4.4): number of real roots of `z³ + uz + v` — three inside the cusp
`4u³ + 27v² < 0`, two on the discriminant curve away from the origin (two roots collide),
one outside the cusp and at the catastrophe point. -/
theorem ncard_roots (u v : ℝ) :
    (roots u v).ncard = if Δ u v < 0 then 3 else if 0 < Δ u v ∨ u = 0 then 1 else 2 := by
  rcases lt_trichotomy (Δ u v) 0 with h | h | h
  · simp [h, three_roots h]
  · simp [h, on_Δ h]
  · simp [h, h.not_gt, one_root h]

/-! ## Regimes of one neuron -/

/-- "For u > 0 it looks like a linear function, it is monotonic": the neuron map is strictly
monotone exactly in the regime `u ≥ 0`. -/
theorem strictMono_iff (u v : ℝ) : StrictMono (P u v) ↔ 0 ≤ u := by
  refine ⟨fun h => not_lt.1 fun hu => ?_, fun hu x y hxy => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := neg_sq hu
    have := h (neg_lt_self hs); unfold P at this; nlinarith [pow_pos hs 3]
  · unfold P
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y, mul_pos (sub_pos.2 hxy) (sub_pos.2 hxy)]

/-- "For u = 0 the critical points collide": `P_{u,v}` has 2 critical points for `u < 0`, 1 at
the catastrophe point `u = 0`, none for `u > 0`. -/
theorem ncard_crit (u v : ℝ) : {z : ℝ | deriv (P u v) z = 0}.ncard =
    if u < 0 then 2 else if u = 0 then 1 else 0 := by
  have hP z : deriv (P u v) z = 3 * z ^ 2 + u := by
    unfold P; convert (((hasDerivAt_pow 3 z).add ((hasDerivAt_id z).const_mul u)).add_const v).deriv
      using 1 <;> first | rfl | simp
  simp only [hP]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · obtain ⟨s, hs, rfl⟩ := neg_sq hu
    refine (if_pos hu).symm ▸ ncard_eq_two.2 ⟨s, -s, (neg_lt_self hs).ne', ext fun z => ?_⟩
    rw [mem_ofPred_eq, show 3 * z ^ 2 + -3 * s ^ 2 = 3 * ((z - s) * (z + s)) by ring]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg]
  · simp
  · rw [if_neg hu.not_gt, if_neg hu.ne', show {z : ℝ | 3 * z ^ 2 + u = 0} = ∅ from
      eq_empty_of_forall_notMem fun z (hz : 3 * z ^ 2 + u = 0) => by nlinarith [sq_nonneg z]]
    exact ncard_empty _

/-- "For u < 0 there exist a unique stable minimum and a unique saddle point which limits its
basin of attraction": a local minimum at `√(-u/3)` and a local maximum at `-√(-u/3)`. -/
theorem bistable {u : ℝ} (hu : u < 0) (v : ℝ) :
    IsLocalMin (P u v) √(-u / 3) ∧ IsLocalMax (P u v) (-√(-u / 3)) := by
  obtain ⟨s, hs, rfl⟩ := neg_sq hu
  rw [show -(-3 * s ^ 2) / 3 = s ^ 2 by ring, Real.sqrt_sq hs.le]
  constructor
  · filter_upwards [lt_mem_nhds (show -2 * s < s by linarith)] with z hz
    unfold P; nlinarith [mul_nonneg (sq_nonneg (z - s)) (by linarith : (0:ℝ) ≤ z + 2 * s)]
  · filter_upwards [gt_mem_nhds (show -s < 2 * s by linarith)] with z hz
    unfold P; nlinarith [mul_nonneg (sq_nonneg (z + s)) (by linarith : (0:ℝ) ≤ 2 * s - z)]

/-! ## Inverting a layer -/

lemma roots_finite (u v : ℝ) : (roots u v).Finite ∧ (roots u v).ncard ≤ 3 := by
  have h := ncard_roots u v
  refine ⟨finite_of_ncard_ne_zero ?_, ?_⟩ <;> rw [h] <;> split_ifs <;> simp

/-- "If α is an invertible endomorphism, the set of inversions has a finite number of
solutions": for a layer of `m` cusp neurons `η ↦ (σ(αη)ₐ³ + uₐ σ(αη)ₐ + vₐ)ₐ`, with `σ` and `α`
injective, every output `c` has at most `3^m` preimages. -/
theorem inversions {m : ℕ} {H : Type*} (α : H → Fin m → ℝ) (hα : Function.Injective α)
    (σ : ℝ → ℝ) (hσ : Function.Injective σ) (u v c : Fin m → ℝ) :
    {η : H | ∀ a, P (u a) (v a) (σ (α η a)) = c a}.encard ≤ 3 ^ m := by
  have hφ : Function.Injective fun η a => σ (α η a) := fun x y h =>
    hα (funext fun a => hσ (congrFun h a))
  calc _ = ((fun η a => σ (α η a)) '' {η | ∀ a, P (u a) (v a) (σ (α η a)) = c a}).encard :=
          hφ.injOn.encard_image.symm
    _ ≤ (pi univ fun a => roots (u a) (v a - c a)).encard := by
          refine encard_le_encard ?_
          rintro _ ⟨η, hη, rfl⟩ a -
          simp only [roots, P, mem_ofPred_eq] at hη ⊢; linarith [hη a]
    _ = ∏ a, (roots (u a) (v a - c a)).encard := encard_pi_eq_prod_encard
    _ ≤ ∏ _a : Fin m, (3 : ℕ∞) := Finset.prod_le_prod' fun a _ => by
          obtain ⟨hf, h3⟩ := roots_finite (u a) (v a - c a)
          rw [← hf.cast_ncard_eq]; exact_mod_cast h3
    _ = 3 ^ m := by simp

/-- The bound `3^m` is sharp: in the polynomial model (`σ = α = id`) the layer with
`u = -3, v = 0` has exactly `3^m` preimages of `0`. -/
theorem inversions_sharp (m : ℕ) :
    {η : Fin m → ℝ | ∀ a, P (-3) 0 (η a) = 0}.encard = 3 ^ m := by
  calc _ = (pi univ fun _ : Fin m => roots (-3) 0).encard := by congr 1; ext η; simp [roots]
    _ = 3 ^ m := by
          rw [encard_pi_eq_prod_encard, ← (roots_finite _ _).1.cast_ncard_eq,
            three_roots (by norm_num [Δ])]; simp

end Cusp
