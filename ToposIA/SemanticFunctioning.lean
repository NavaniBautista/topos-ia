/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Logic
import ToposIA.Information

/-!
# Belfiore–Bennequin's semantic functioning, on data

Belfiore–Bennequin (BB) define a **semantic functioning** of a network (§2.3, p. 34): at each layer
`U`, a quotient `D_U` of the possible activities with a map `S_U` from `D_U` to the theories of the
language of `U`, coherent with what is asked at the output. They also sketch a **crude logical
information**: the fraction of the wanted decisions that the activity predicts, averaged over the
inputs. Both are definitions without theorems. On a network with data (`ToposIA.Data`) the quotient
is given, the states of a point (`states`), and this file proves what the sketch says.

* `theory N y ω` (p. 34): the propositions that `y` decides and that hold at `ω`. It depends only on
  the state of `ω` (`theory_congr`): it is BB's map `S_U : D_U → Θ_U`. Everything it asserts is true
  at `ω`, the state of `ω` is its strongest member (`mem_theory_iff`), and it is complete on the
  language of `y` (`compl_mem_theory_iff`).
* `theory_coherent`, **(3.24), exactly** (p. 57): what a lower point expresses is what a higher
  point expresses, restricted to the language of the lower one. BB checked this coherence on small
  networks "only approximately, i.e. with high probability" (p. 58). On data it is an identity; the
  approximate version is the graded truth (`truth_monotone`).
* `agreement_iff` (p. 59: "only the agreement deserves to be really named semantics"): the samples
  whose expressed theory contains `P` are exactly the samples of `P` iff `y` decides `P`.
* `crudeInfo` (p. 34): the crude logical information of `y` for finitely many wanted decisions. It
  is the mean graded truth of the decisions (`crudeInfo_eq`), it grows up the site
  (`crudeInfo_monotone`), and it is `1` iff `y` decides them all (`crudeInfo_eq_one_iff`).
* `decided_of_output` ((3.1)–(3.4), pp. 45–46, and pp. 58–59): a proposition about what an output
  sees (its cat's manifold) is decided at every point above that output.
* **Carnap and Bar-Hillel** ((3.59)–(3.64), pp. 66–68), namespace `CBH`: a theory is the set of
  samples where it holds, conditioning is `T|Q = Qᶜ ∪ T` (p. 54), and the content of `T` is the
  measure of what it excludes. The double difference (3.61) of the content is the measure of
  `Qᶜ ∩ (T' \ T)` (`CBH.dd_content`), so the content is concave (3.62), and so is the logarithm of
  the measure (`CBH.dd_log_nonneg`). **But no function is strictly concave** in the sense of (3.61)
  once `¬P` has two points (`CBH.not_strictConcave`): if `¬Q ≤ T`, conditioning by `Q` fixes `T`
  and `T'`, and the double difference vanishes for every function (`CBH.dd_of_compl_subset`). BB
  take the logarithm to obtain strict concavity (pp. 67 and 130); it cannot, and the semantic
  distance of p. 77 assumes it.
* `mean_info_eq_entropy`: averaged over the samples, the Carnap–Bar-Hillel information `−log m(T)`
  (3.64) of the theory that `y` expresses is the Shannon entropy of the states of `y`, so it grows
  up the site (`mean_info_monotone`).
* **Thm 2.1 on data** (p. 31 and (2.30)). For `x ≤ y`, BB's two maps between the propositions of
  `x` and of `y` are, on data, the inclusion `π_★ = τ'` of the language of `x` in that of `y` (the
  inverse image along the restriction) and the saturation `π^★ = λ = sat` (the direct image), as in
  their topological reading (p. 51). Between realized activities the restriction is onto, so the
  strong hypothesis (2.30), `λ ∘ τ' = π^★π_★ = Id`, always holds (`image_preimage_realized`), and a
  proposition about the samples goes down to `x` and back without loss iff `x` decides it
  (`travels_iff`). Conditioning (def. 3.1) is an action that preserves the theories excluding `P`
  (Props 3.1–3.2: `CBH.cond_inter`, `CBH.cond_subset_compl`). The identity used in the proofs of
  Thm 3.1 and Lemma 3.4, `π^★(π_★Q ⇒ T) = Q ⇒ π^★T`, holds (`sat_cond`). The naturality (3.16),
  which BB state under the strong hypothesis, holds iff `x` decides the conditioning proposition
  (`cond_natural_iff`): it needs `π_★π^★Q = Q`, not `π^★π_★ = Id`.
-/

open Finset Real VigneauxSite

namespace Γ

/-! ## Carnap and Bar-Hillel: theories as sets of samples -/

namespace CBH

variable {Ω : Type*}

/-- **Conditioning** (BB def. 3.1, (3.11)): `T|Q = (Q ⇒ T)`, in the Boolean case `Qᶜ ∪ T` (p. 54).
-/
def cond (T Q : Set Ω) : Set Ω := Qᶜ ∪ T

/-- **Prop 3.1**: conditioning is an action of the propositions under `∧`, by (3.13). -/
theorem cond_inter (T Q Q' : Set Ω) : cond T (Q ∩ Q') = cond (cond T Q') Q := by
  simp only [cond, Set.compl_inter, Set.union_assoc]

/-- **Prop 3.2**: conditioning by a proposition implied by `P` preserves the theories excluding `P`.
-/
theorem cond_subset_compl {P Q T : Set Ω} (hPQ : P ⊆ Q) (hT : T ⊆ Pᶜ) : cond T Q ⊆ Pᶜ :=
  Set.union_subset (Set.compl_subset_compl.2 hPQ) hT

/-- The double difference (3.61) of a function `ψ` of theories. -/
def dd (ψ : Set Ω → ℝ) (Q T T' : Set Ω) : ℝ := ψ (cond T Q) - ψ T - ψ (cond T' Q) + ψ T'

/-- If `¬Q ≤ T ≤ T'`, conditioning by `Q` fixes `T` and `T'`, and the double difference of **every**
function vanishes. -/
theorem dd_of_compl_subset (ψ : Set Ω → ℝ) {Q T T' : Set Ω} (hQ : Qᶜ ⊆ T) (h : T ⊆ T') :
    dd ψ Q T T' = 0 := by
  rw [dd, cond, cond, Set.union_eq_right.2 hQ, Set.union_eq_right.2 (hQ.trans h)]
  ring

/-- BB's **strict concavity** (p. 67), read as charitably as possible: the double difference (3.61)
is strictly positive for every `Q ≥ P` other than `⊤` and all theories `T < T'` excluding `P`. (Read
literally, with `T ≤ T'` and any `Q ≥ P`, it already fails at `T = T'` or `Q = ⊤`.) -/
def StrictConcave (P : Set Ω) (ψ : Set Ω → ℝ) : Prop :=
  ∀ Q T T', P ⊆ Q → Q ≠ Set.univ → T ⊂ T' → T' ⊆ Pᶜ → 0 < dd ψ Q T T'

/-- **No function of theories is strictly concave** once `¬P` has two points `a ≠ b`: take
`Q = ¬{a}`, `T = {a}` and `T' = {a, b}`. The logarithm proposed by BB (pp. 67 and 130) is no
exception. -/
theorem not_strictConcave {P : Set Ω} {a b : Ω} (ha : a ∉ P) (hb : b ∉ P) (hab : a ≠ b)
    (ψ : Set Ω → ℝ) : ¬ StrictConcave P ψ := by
  intro hψ
  have hsub : ({a} : Set Ω) ⊆ {a, b} := Set.singleton_subset_iff.2 (Set.mem_insert a {b})
  have hpos := hψ {a}ᶜ {a} {a, b}
    (fun x hx (hxa : x = a) => ha (hxa ▸ hx))
    (fun hQ => (Set.ext_iff.1 hQ a).2 trivial rfl)
    ⟨hsub, fun h => hab (h (Set.mem_insert_of_mem a (Set.mem_singleton b))).symm⟩
    (Set.insert_subset_iff.2 ⟨ha, Set.singleton_subset_iff.2 hb⟩)
  rw [dd_of_compl_subset ψ (by simp) hsub] at hpos
  exact lt_irrefl 0 hpos

variable [Fintype Ω]

/-- The measure of a set of samples. -/
noncomputable def m (p : Ω → ℝ) (T : Set Ω) : ℝ := ∑ ω, T.indicator p ω

/-- The **content** of a theory (Carnap and Bar-Hillel, p. 67): the measure of what it excludes. -/
noncomputable def content (p : Ω → ℝ) (T : Set Ω) : ℝ := m p Tᶜ

lemma m_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (T : Set Ω) : 0 ≤ m p T :=
  Finset.sum_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => hp ω) ω

lemma m_union {p : Ω → ℝ} {A B : Set Ω} (h : Disjoint A B) : m p (A ∪ B) = m p A + m p B := by
  simp only [m, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => congrFun (Set.indicator_union_of_disjoint h p) ω

/-- **The double difference of the content** (3.62): for `T ≤ T'` it is the measure of
`¬Q ∩ (T' \ T)`. -/
theorem dd_content (p : Ω → ℝ) {Q T T' : Set Ω} (h : T ⊆ T') :
    dd (fun S => -content p S) Q T T' = m p (Qᶜ ∩ (T' \ T)) := by
  classical
  have key : ∀ ω, -(cond T Q)ᶜ.indicator p ω + Tᶜ.indicator p ω + (cond T' Q)ᶜ.indicator p ω
      - T'ᶜ.indicator p ω = (Qᶜ ∩ (T' \ T)).indicator p ω := by
    intro ω
    by_cases hT : ω ∈ T
    · have hT' : ω ∈ T' := h hT
      by_cases hQ : ω ∈ Q <;> simp [cond, hQ, hT, hT']
    · by_cases hQ : ω ∈ Q <;> by_cases hT' : ω ∈ T' <;>
        simp [cond, hQ, hT, hT']
  calc dd (fun S => -content p S) Q T T'
      = ∑ ω, (-(cond T Q)ᶜ.indicator p ω + Tᶜ.indicator p ω + (cond T' Q)ᶜ.indicator p ω
          - T'ᶜ.indicator p ω) := by
        simp only [dd, content, m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]
        ring
    _ = m p (Qᶜ ∩ (T' \ T)) := Finset.sum_congr rfl fun ω _ => key ω

/-- **The content is concave** (3.62). -/
theorem dd_content_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {Q T T' : Set Ω} (h : T ⊆ T') :
    0 ≤ dd (fun S => -content p S) Q T T' := by
  rw [dd_content p h]
  exact m_nonneg hp _

/-- The double difference of the content **vanishes when `T' ∧ ¬Q ≤ T`**, as BB remark (p. 67). -/
theorem dd_content_eq_zero (p : Ω → ℝ) {Q T T' : Set Ω} (h : T ⊆ T') (h' : T' ∩ Qᶜ ⊆ T) :
    dd (fun S => -content p S) Q T T' = 0 := by
  have he : Qᶜ ∩ (T' \ T) = ∅ := by
    ext ω
    constructor
    · rintro ⟨hQ, hT', hT⟩
      exact absurd (h' ⟨hT', hQ⟩) hT
    · intro hω
      exact hω.elim
  simp [dd_content p h, m, he]

/-- **The logarithm of the measure is concave** (`ψ = ln m`, (3.63)–(3.64) up to constants): its
double difference is non-negative for `T ≤ T'` with `m(T) > 0`. -/
theorem dd_log_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {Q T T' : Set Ω} (h : T ⊆ T')
    (hT : 0 < m p T) : 0 ≤ dd (fun S => log (m p S)) Q T T' := by
  have e1 : m p (cond T Q) = m p T + m p (Qᶜ \ T) := by
    rw [← m_union Set.disjoint_sdiff_right, Set.union_sdiff_self, cond, Set.union_comm]
  have e2 : m p (cond T' Q) = m p T' + m p (Qᶜ \ T') := by
    rw [← m_union Set.disjoint_sdiff_right, Set.union_sdiff_self, cond, Set.union_comm]
  have e3 : m p (Qᶜ \ T) = m p (Qᶜ \ T') + m p (Qᶜ ∩ (T' \ T)) := by
    rw [← m_union]
    · congr 1
      ext ω
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      have := @h ω
      tauto
    · rw [Set.disjoint_left]
      intro ω h1 h2
      exact h1.2 h2.2.1
  have e4 : m p T' = m p T + m p (T' \ T) := by
    rw [← m_union Set.disjoint_sdiff_right, Set.union_sdiff_cancel h]
  have hu := m_nonneg hp (Qᶜ \ T')
  have hv := m_nonneg hp (Qᶜ ∩ (T' \ T))
  have ht := m_nonneg hp (T' \ T)
  have hT' : 0 < m p T' := by linarith
  have hA : 0 < m p (cond T Q) := by linarith [m_nonneg hp (Qᶜ \ T)]
  have hB : 0 < m p (cond T' Q) := by linarith
  have key : m p T * m p (cond T' Q) ≤ m p (cond T Q) * m p T' := by
    rw [e1, e2, e3, e4]
    nlinarith [mul_nonneg hu ht, mul_nonneg hv hT.le, mul_nonneg hv ht]
  have hlog := Real.log_le_log (mul_pos hT hB) key
  rw [Real.log_mul hT.ne' hB.ne', Real.log_mul hA.ne' hT'.ne'] at hlog
  simp only [dd]
  linarith

end CBH

variable {G : Γ} {Ω : Type*} (N : Net G Ω)

/-! ## The theory expressed by a point (BB §2.3, p. 34) -/

/-- The **state** of the sample `ω` at the point `y`: the samples that `y` cannot tell from `ω` (the
block of `states N y` that contains `ω`). -/
def state (y : X G) (ω : Ω) : Set Ω := obs N y ⁻¹' {obs N y ω}

/-- The **theory expressed** by `y` on the sample `ω` (BB §2.3, p. 34): the propositions that `y`
decides and that hold at `ω`. -/
def theory (y : X G) (ω : Ω) : Set (Set Ω) := {P | Decided N y P ∧ ω ∈ P}

lemma mem_state {y : X G} {ω ω' : Ω} : ω' ∈ state N y ω ↔ obs N y ω' = obs N y ω := Iff.rfl

lemma self_mem_state (y : X G) (ω : Ω) : ω ∈ state N y ω := rfl

/-- A state is decided at its point. -/
lemma decided_state (y : X G) (ω : Ω) : Decided N y (state N y ω) :=
  (decided_iff_preimage N y _).2 ⟨_, rfl⟩

/-- Going down the site, states can only grow. -/
lemma state_anti {x y : X G} (h : x ≤ y) (ω : Ω) : state N y ω ⊆ state N x ω := by
  intro ω' hω'
  have e : obs N y ω' = obs N y ω := hω'
  change obs N x ω' = obs N x ω
  rw [obs_res N h ω', obs_res N h ω, e]

/-- **The theory is the principal filter of the state**: `P` belongs to it iff `y` decides `P` and
`P` contains the state of `ω`. So everything it asserts is true at `ω`, and the state is its
strongest member (`state_mem_theory`). -/
theorem mem_theory_iff {y : X G} {ω : Ω} {P : Set Ω} :
    P ∈ theory N y ω ↔ Decided N y P ∧ state N y ω ⊆ P := by
  constructor
  · rintro ⟨hP, hω⟩
    refine ⟨hP, fun ω' hω' => ?_⟩
    have e : obs N y ω' = obs N y ω := hω'
    by_contra hn
    exact (decided_iff_separates N y P).1 hP ω ω' hω hn e.symm
  · rintro ⟨hP, hs⟩
    exact ⟨hP, hs (self_mem_state N y ω)⟩

theorem state_mem_theory (y : X G) (ω : Ω) : state N y ω ∈ theory N y ω :=
  ⟨decided_state N y ω, self_mem_state N y ω⟩

/-- **The theory depends only on the state** (BB's map `S_U : D_U → Θ_U`). -/
theorem theory_congr {y : X G} {ω ω' : Ω} (h : obs N y ω = obs N y ω') :
    theory N y ω = theory N y ω' := by
  have hs : state N y ω = state N y ω' := by simp only [state, h]
  ext P
  rw [mem_theory_iff, mem_theory_iff, hs]

/-- **The theory is complete** on the language of `y`: of a decided proposition and its negation,
exactly one belongs to it. -/
theorem compl_mem_theory_iff {y : X G} {ω : Ω} {P : Set Ω} (hP : Decided N y P) :
    Pᶜ ∈ theory N y ω ↔ P ∉ theory N y ω := by
  simp only [theory, Set.mem_ofPred_eq, Set.mem_compl_iff, decided_compl N hP, hP, true_and]

/-- **(3.24), exactly** (p. 57): what a lower point `x` expresses is what a higher point `y`
expresses, restricted to the language of `x`. -/
theorem theory_coherent {x y : X G} (h : x ≤ y) (ω : Ω) :
    theory N x ω = theory N y ω ∩ {P | Decided N x P} := by
  ext P
  simp only [theory, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, hω⟩ => ⟨⟨decided_mono N h hx, hω⟩, hx⟩, fun ⟨⟨_, hω⟩, hx⟩ => ⟨hx, hω⟩⟩

/-- Going up the site, the expressed theory can only grow. -/
theorem theory_mono {x y : X G} (h : x ≤ y) (ω : Ω) : theory N x ω ⊆ theory N y ω := by
  rw [theory_coherent N h ω]
  exact Set.inter_subset_left

/-- **The agreement** (p. 59): the samples whose expressed theory contains `P` are exactly the
samples of `P` iff `y` decides `P`. -/
theorem agreement_iff (y : X G) (P : Set Ω) : {ω | P ∈ theory N y ω} = P ↔ Decided N y P := by
  by_cases hP : Decided N y P
  · simp [theory, hP]
  · simp only [theory, Set.mem_ofPred_eq, hP, false_and, Set.ofPred_false, iff_false]
    rintro rfl
    exact hP (decided_empty N y)

/-- **The cat's manifold of an output is decided above it** ((3.1)–(3.4), pp. 45–46; pp. 58–59): a
proposition about what the point `o` sees is decided at every point `y ≥ o`. -/
theorem decided_of_output {o y : X G} (h : o ≤ y) (S : Set (Loc N.f N.w o)) :
    Decided N y (obs N o ⁻¹' S) := by
  rw [decided_iff_preimage]
  exact ⟨Loc.res h ⁻¹' S, by rw [obs_comp N h]; rfl⟩

/-! ## The crude logical information (BB p. 34) -/

/-- The state of `ω` at `y` **predicts** `P` when it lies inside `P` or inside `¬P`: the activity
of `y` on `ω` tells whether `ω ∈ P`. -/
def predicts (y : X G) (ω : Ω) (P : Set Ω) : Prop := state N y ω ⊆ P ∨ state N y ω ⊆ Pᶜ

/-- The state predicts `P` iff it is not mixed (`Graded.mixed`). -/
lemma predicts_iff {y : X G} {ω : Ω} {P : Set Ω} :
    predicts N y ω P ↔ obs N y ω ∉ Graded.mixed (obs N y) P := by
  constructor
  · rintro (h | h) ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩
    · exact hb (h (show b ∈ state N y ω from hfb))
    · exact h (show a ∈ state N y ω from hfa) ha
  · intro h
    by_contra hc
    simp only [predicts, not_or, Set.not_subset] at hc
    obtain ⟨⟨a, ha, haP⟩, ⟨b, hb, hbP⟩⟩ := hc
    exact h ⟨⟨b, by by_contra hn; exact hbP hn, hb⟩, ⟨a, haP, ha⟩⟩

lemma predicts_mono {x y : X G} (h : x ≤ y) {ω : Ω} {P : Set Ω} (hx : predicts N x ω P) :
    predicts N y ω P :=
  hx.imp (state_anti N h ω).trans (state_anti N h ω).trans

section Crude

variable [Fintype Ω] (μ : Ω → ℝ)

open scoped Classical in
/-- BB's **crude logical information** (p. 34): for the wanted decisions `D`, the fraction of them
that the state of a sample predicts, averaged over the samples with the weights `μ`. -/
noncomputable def crudeInfo (y : X G) (D : Finset (Set Ω)) : ℝ :=
  ∑ ω, μ ω * ((D.filter (predicts N y ω)).card / D.card)

/-- **The crude information is the mean graded truth of the wanted decisions** (`μ` a law). -/
theorem crudeInfo_eq (h1 : ∑ ω, μ ω = 1) (y : X G) (D : Finset (Set Ω)) :
    crudeInfo N μ y D = (∑ P ∈ D, Graded.truth (obs N y) (w := μ) P) / D.card := by
  classical
  have key : ∀ P : Set Ω, Graded.truth (obs N y) (w := μ) P =
      ∑ ω, if predicts N y ω P then μ ω else 0 := by
    intro P
    rw [Graded.truth, Graded.mass, h1, div_one, Graded.defect, Finset.sum_filter, ← h1,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : predicts N y ω P
    · rw [if_neg ((predicts_iff N).1 hp), if_pos hp, sub_zero]
    · rw [if_pos (not_not.1 (mt (predicts_iff N).2 hp)), if_neg hp, sub_self]
  rw [crudeInfo, Finset.sum_congr rfl fun P _ => key P, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The crude information grows up the site.** -/
theorem crudeInfo_monotone (hμ : ∀ ω, 0 ≤ μ ω) {x y : X G} (h : x ≤ y) (D : Finset (Set Ω)) :
    crudeInfo N μ x D ≤ crudeInfo N μ y D := by
  classical
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun P hP => by
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨hP.1, predicts_mono N h hP.2⟩

/-- **The crude information is `1` iff the point decides every wanted decision** (`μ` a law charging
every sample). -/
theorem crudeInfo_eq_one_iff (hμ : ∀ ω, 0 < μ ω) (h1 : ∑ ω, μ ω = 1) (y : X G)
    {D : Finset (Set Ω)} (hD : D.Nonempty) :
    crudeInfo N μ y D = 1 ↔ ∀ P ∈ D, Decided N y P := by
  have hc : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  rw [crudeInfo_eq N μ h1, div_eq_one_iff_eq hc.ne']
  have hle : ∀ P ∈ D, Graded.truth (obs N y) (w := μ) P ≤ 1 :=
    fun P _ => (Graded.truth_mem (obs N y) (fun ω => (hμ ω).le) P).2
  constructor
  · intro h P hP
    rw [← truth_eq_one_iff N μ hμ]
    have h0 : ∑ P ∈ D, (1 - Graded.truth (obs N y) (w := μ) P) = 0 := by
      rw [Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul, mul_one, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun P hP => sub_nonneg.2 (hle P hP)).1 h0 P hP
    linarith
  · intro h
    rw [Finset.sum_congr rfl fun P hP => (truth_eq_one_iff N μ hμ y P).2 (h P hP)]
    simp

end Crude

/-! ## Carnap and Bar-Hillel meet Shannon -/

section Shannon

variable [Fintype Ω]

open scoped Classical in
/-- **Carnap and Bar-Hillel meet Shannon.** Averaged over the samples, the Carnap–Bar-Hillel
information `−log m(T)` (3.64) of the theory that `y` expresses (whose models are the state of the
sample) is the Shannon entropy of the states of `y`. -/
theorem mean_info_eq_entropy (p : Ω → ℝ) (y : X G) :
    ∑ ω, p ω * -log (CBH.m p (state N y ω)) = Hs p (states N y) := by
  have hm : ∀ ω, CBH.m p (state N y ω) =
      Entropy.mass p (Quotient.mk (states N y)) (Quotient.mk (states N y) ω) := by
    intro ω
    simp only [CBH.m, Entropy.mass, Finset.sum_filter, Set.indicator_apply]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hc : obs N y ω' = obs N y ω
    · rw [if_pos (show ω' ∈ state N y ω from hc), if_pos (Quotient.sound hc)]
    · rw [if_neg (show ω' ∉ state N y ω from hc), if_neg fun h => hc (Quotient.exact h)]
  rw [Hs, H_eq_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [hm ω, mul_neg]

/-- **So the Carnap–Bar-Hillel information of what a point expresses grows up the site.** -/
theorem mean_info_monotone {p : Ω → ℝ} (hp : IsLaw p) {x y : X G} (h : x ≤ y) :
    ∑ ω, p ω * -log (CBH.m p (state N x ω)) ≤ ∑ ω, p ω * -log (CBH.m p (state N y ω)) := by
  rw [mean_info_eq_entropy, mean_info_eq_entropy]
  exact entropy_monotone N hp h

end Shannon

/-! ## Thm 2.1 on data: what travels between two points -/

/-- **(2.30) on data**: between realized activities the restriction is onto, so pulling a set of
realized activities of `x` back to `y` and pushing it forward again gives it back: `λ ∘ τ' = Id`. -/
theorem image_preimage_realized {x y : X G} (h : x ≤ y) {S : Set (Loc N.f N.w x)}
    (hS : S ⊆ Set.range (obs N x)) :
    Loc.res h '' (Loc.res h ⁻¹' S ∩ Set.range (obs N y)) = S := by
  apply subset_antisymm
  · rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
    exact hs
  · intro s hs
    obtain ⟨ω, rfl⟩ := hS hs
    refine ⟨obs N y ω, ⟨?_, ω, rfl⟩, (obs_res N h ω).symm⟩
    change Loc.res h (obs N y ω) ∈ S
    rw [← obs_res N h ω]
    exact hs

/-- The **saturation** of `P` at `x`: the samples whose state at `x` meets `P`, the smallest
proposition decided at `x` that contains `P` (`τ' ∘ λ` on data). -/
def sat (x : X G) (P : Set Ω) : Set Ω := obs N x ⁻¹' (obs N x '' P)

/-- **What travels** (Thm 2.1 on data): pushing a proposition from `y` down to `x` (`λ`, the image
along the restriction) and pulling it back to the samples gives the saturation at `x`; it gives `P`
back iff `x` decides `P`. -/
theorem travels_iff {x y : X G} (h : x ≤ y) (P : Set Ω) :
    obs N x ⁻¹' (Loc.res h '' (obs N y '' P)) = P ↔ Decided N x P := by
  rw [← Set.image_comp, ← obs_comp N h, decided_iff_saturated]

/-- **The identity in the proofs of Thm 3.1 and Lemma 3.4** ((3.52)), on data:
`π^★(π_★Q ⇒ T) = Q ⇒ π^★T`. Saturating at `x` commutes with conditioning by a proposition that `x`
decides. -/
theorem sat_cond {x : X G} {Q : Set Ω} (hQ : Decided N x Q) (T : Set Ω) :
    sat N x (CBH.cond T Q) = CBH.cond (sat N x T) Q := by
  have hc : sat N x Qᶜ = Qᶜ := (decided_iff_saturated N x _).1 (decided_compl N hQ)
  simp only [sat, CBH.cond, Set.image_union, Set.preimage_union] at hc ⊢
  rw [hc]

/-- **The naturality (3.16), on data.** With `π^★ = sat` and `π_★` the inclusion, (3.16)
`(π^★Q).T = π^★[Q.π_★T]` reads `(π^★Q)ᶜ ∪ T = π^★(Qᶜ ∪ T)`; it holds for every theory `T` decided at
`x` iff `x` decides `Q`. BB state it under the strong hypothesis `π^★π_★ = Id` (p. 55), which always
holds on data (`image_preimage_realized`): what (3.16) needs is `π_★π^★Q = Q`. -/
theorem cond_natural_iff (x : X G) (Q : Set Ω) :
    (∀ T, Decided N x T → CBH.cond T (sat N x Q) = sat N x (CBH.cond T Q)) ↔ Decided N x Q := by
  constructor
  · intro h
    have h0 := h ∅ (decided_empty N x)
    simp only [CBH.cond, Set.union_empty, sat] at h0
    rw [decided_iff_saturated]
    refine subset_antisymm (fun ω hω => ?_) (Set.subset_preimage_image _ _)
    by_contra hn
    have : ω ∈ obs N x ⁻¹' (obs N x '' Qᶜ) := Set.subset_preimage_image _ _ hn
    rw [← h0] at this
    exact this hω
  · intro hQ T hT
    have hs : sat N x Q = Q := (decided_iff_saturated N x Q).1 hQ
    have ht : sat N x T = T := (decided_iff_saturated N x T).1 hT
    rw [sat_cond N hQ, hs, ht]

end Γ
