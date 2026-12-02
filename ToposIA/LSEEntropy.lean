import ToposIA.Entropy

/-!
# Log-sum-exp is the maximum regularized by Shannon entropy

Blondel–Roulet, *The Elements of Differentiable Programming* (arXiv:2403.14606), Prop 13.9: with the
negentropy `Ω(π) = ⟨π, log π⟩`, the smoothed maximum is `max_Ω(u) = log ∑ⱼ exp uⱼ`. Equivalently

  `log ∑ᵢ exp xᵢ = max_{π ∈ Δ} ⟨π, x⟩ + H(π)`,

(in Lean the vector `π` is written `w`, because `π` is `Real.pi`), and the maximum is attained at the softmax `π*ᵢ = exp xᵢ / ∑ⱼ exp xⱼ`.

* `gibbs`: `⟨π, x⟩ + H(π) ≤ log ∑ exp x` for every probability vector `π` (Gibbs' inequality).
* `softmax_attains`: equality at the softmax.
* `lse_isGreatest`: the two together, as `IsGreatest`.
* `lse_temp_isGreatest`: with temperature `1/p` (`p > 0`): `(1/p) log ∑ exp (p xᵢ)` is the maximum of
  `⟨π, x⟩ + (1/p) H(π)`. This is the conjunction `∩ᵖ` of Quantitative Linear Logic (`QLL.lean`).
* `H_id`: the `H(π)` above is `Entropy.H π id`, the same entropy as Part 4 (the cocycle).

*Idea.* For each `i`, `log t ≤ t − 1` (here `y + 1 ≤ exp y`) with `t = exp(xᵢ − L)/πᵢ` gives
`πᵢ xᵢ − πᵢ log πᵢ ≤ πᵢ L + exp(xᵢ − L) − πᵢ`. Summing, with `L = log ∑ exp x`, the right side is `L`.
-/

open Finset Real

namespace LSEEntropy

variable {ι : Type*} [Fintype ι]

/-- The termwise Gibbs bound: `w x − w log w ≤ w L + exp(x − L) − w` for `w ≥ 0`. -/
lemma term_le {w : ℝ} (x L : ℝ) (hw : 0 ≤ w) :
    w * x + negMulLog w ≤ w * L + exp (x - L) - w := by
  rcases hw.eq_or_lt with h | h
  · subst h; simp [(exp_pos _).le]
  · have key := add_one_le_exp (x - L - log w)
    rw [exp_sub, exp_log h] at key
    have h2 := mul_le_mul_of_nonneg_left key h.le
    rw [mul_div_cancel₀ _ h.ne'] at h2
    have e : w * (x - L - log w + 1) = w * x - w * L - w * log w + w := by ring
    simp only [negMulLog]
    linarith

/-- **Gibbs' inequality**: `⟨w, x⟩ + H(w) ≤ log ∑ exp x` on the probability simplex. -/
theorem gibbs [Nonempty ι] (x w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    ∑ i, w i * x i + ∑ i, negMulLog (w i) ≤ log (∑ i, exp (x i)) := by
  set Z := ∑ i, exp (x i) with hZ
  have hZpos : 0 < Z := sum_pos (fun i _ => exp_pos _) univ_nonempty
  have hsum : ∑ i, exp (x i - log Z) = 1 := by
    simp only [exp_sub, exp_log hZpos, ← sum_div, ← hZ, div_self hZpos.ne']
  calc ∑ i, w i * x i + ∑ i, negMulLog (w i) = ∑ i, (w i * x i + negMulLog (w i)) := by
        rw [sum_add_distrib]
    _ ≤ ∑ i, (w i * log Z + exp (x i - log Z) - w i) := sum_le_sum fun i _ => term_le _ _ (hw i)
    _ = log Z := by rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, h1, hsum]; ring

/-- The softmax. -/
noncomputable def softmax (x : ι → ℝ) (i : ι) : ℝ := exp (x i) / ∑ j, exp (x j)

lemma softmax_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ softmax x i :=
  div_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)

lemma sum_softmax [Nonempty ι] (x : ι → ℝ) : ∑ i, softmax x i = 1 := by
  have hZ : 0 < ∑ j, exp (x j) := sum_pos (fun i _ => exp_pos _) univ_nonempty
  simp only [softmax, ← sum_div, div_self hZ.ne']

/-- **The maximum is attained at the softmax.** -/
theorem softmax_attains [Nonempty ι] (x : ι → ℝ) :
    ∑ i, softmax x i * x i + ∑ i, negMulLog (softmax x i) = log (∑ i, exp (x i)) := by
  set Z := ∑ i, exp (x i) with hZ
  have hZpos : 0 < Z := sum_pos (fun i _ => exp_pos _) univ_nonempty
  have hlog : ∀ i, log (softmax x i) = x i - log Z := fun i => by
    rw [softmax, log_div (exp_pos _).ne' hZpos.ne', log_exp]
  simp only [negMulLog, hlog]
  have h1 := sum_softmax x
  calc ∑ i, softmax x i * x i + ∑ i, -softmax x i * (x i - log Z)
      = (∑ i, softmax x i) * log Z := by rw [← sum_add_distrib, sum_mul]; exact sum_congr rfl fun i _ => by ring
    _ = log Z := by rw [show (∑ i, softmax x i) = 1 from h1, one_mul]

/-- The values of `⟨w, x⟩ + H(w)` over the probability simplex. -/
def values (x : ι → ℝ) (t : ℝ) : Set ℝ :=
  {v | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ v = ∑ i, w i * x i + t * ∑ i, negMulLog (w i)}

/-- **Blondel Prop 13.9**: `log ∑ exp x` is the maximum of `⟨w, x⟩ + H(w)` over the simplex. -/
theorem lse_isGreatest [Nonempty ι] (x : ι → ℝ) : IsGreatest (values x 1) (log (∑ i, exp (x i))) :=
  ⟨⟨softmax x, softmax_nonneg x, sum_softmax x, by rw [one_mul, softmax_attains]⟩,
   fun _ ⟨w, hw, h1, hv⟩ => by rw [hv, one_mul]; exact gibbs x w hw h1⟩

/-- **With temperature** `1/p`: `(1/p) log ∑ exp (p xᵢ)` is the maximum of `⟨w, x⟩ + (1/p) H(w)`. -/
theorem lse_temp_isGreatest [Nonempty ι] (x : ι → ℝ) {p : ℝ} (hp : 0 < p) :
    IsGreatest (values x (1 / p)) ((1 / p) * log (∑ i, exp (p * x i))) := by
  have key : ∀ σ : ι → ℝ, ∑ i, σ i * (p * x i) + ∑ i, negMulLog (σ i)
      = p * (∑ i, σ i * x i + 1 / p * ∑ i, negMulLog (σ i)) := fun σ => by
    rw [mul_add, mul_sum, ← mul_assoc, mul_one_div_cancel hp.ne', one_mul]
    congr 1; exact sum_congr rfl fun i _ => by ring
  obtain ⟨⟨w, hw, h1, hv⟩, hub⟩ := lse_isGreatest (fun i => p * x i)
  simp only [one_mul] at hv
  refine ⟨⟨w, hw, h1, ?_⟩, fun v ⟨σ, hσ, hs1, hv'⟩ => ?_⟩
  · rw [hv, key w, ← mul_assoc, one_div_mul_cancel hp.ne', one_mul]
  · have hle := hub ⟨σ, hσ, hs1, rfl⟩
    simp only [one_mul] at hle
    rw [key σ, ← hv'] at hle
    rw [one_div_mul_eq_div, le_div_iff₀ hp, mul_comm]
    exact hle

/-- The entropy of a probability vector, seen as the law of the identity observable, is the
`∑ negMulLog` above: the same `H` that is the fundamental cocycle of Part 4. -/
lemma H_id [DecidableEq ι] (w : ι → ℝ) : Entropy.H w id = ∑ i, negMulLog (w i) := by
  unfold Entropy.H Entropy.mass
  refine sum_congr rfl fun i _ => ?_
  rw [show (univ.filter fun ω : ι => id ω = i) = {i} from by ext; simp]
  simp

end LSEEntropy
