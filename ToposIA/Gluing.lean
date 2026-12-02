/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA.Information

/-!
# Gluing at a merge: what a tang knows is what its tips know together

At a convergent layer `a` the topology `J` has one non-trivial covering: the sieve at `A★` generated
by the tips `a' → A★` (`Cov`). For a gavilla on `(C, J)` the sheaf condition makes the value at `A★`
the compatible families of the tips. The functioning presheaf at the tang `A` is related to it as
follows:

* `Loc.ext_tang`: a local forward pass at the tang is **determined** by its restrictions to the tips
  (injectivity);
* it is **not** in general the whole limit: when a tip is itself computed from other tips, the tang
  imposes that equation and the compatible families do not (`TipNet.tang_not_limit`). The tang is
  "the merge with its equations", the star is "the bare limit";
* `Loc.ext_layer`, `states_layer`: at an ordinary layer the local pass is determined by the activity
  of the layer, so **the state of a layer is its activity**.

Read on the data:

* `obs_tang_eq_of_tips`: two samples that look the same at every tip look the same at the tang `A`;
* `states_tang`: **the states of the tang are the meet of the states of its tips**;
* `states_tang_two`, `entropy_tang_two`, `mutualInfo_tang`: for a merge of two branches, the entropy
  of the tang is `H(t₁) + H(t₂ | t₁)` (Shannon's chain rule on the two branches), and its
  information about any label is the information of the two branches *jointly*. This is where
  synergy lives: it can exceed both branches (`XorNet.synergy`: a label decided by the tang and by
  neither tip).

The convergent layer `a` itself does not have this property: it can lose what its tips knew
together, while its tang keeps it (`XorNet.nonvacuous`: `P` is decided at the tang, not at `a = d
xor n`).
-/

open CategoryTheory Opposite

namespace Γ

variable {G : Γ} {E W : G.V → Type} (f : ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
  (w : ∀ b, W b) {Ω : Type*} (ε : Ω → ∀ b, Input b → E b)

/-- The tang of a convergent layer, as a point of `X`. -/
abbrev tang {a : G.V} (h : Conv a) : X G := ⟨.tang a h, by simp⟩

lemma not_input_of_conv {a : G.V} (h : Conv a) : ¬ Input a := by
  intro hi
  unfold Conv at h
  have : (Finset.univ.filter (G.adj · a)) = ∅ := Finset.filter_eq_empty_iff.2 fun x _ => hi x
  rw [this] at h; simp at h

/-- The value of the observable at a layer is the value of the run there. -/
lemma obs_apply {y : X G} (ω : Ω) (b : Lay y) : (obs f w ε y ω).1 b = val (run f w ε ω) b.1 :=
  val_eq _ b

/-- Two samples have the same observable at `y` iff the runs agree on every layer of `↓y`. -/
lemma obs_eq_iff {y : X G} (ω ω' : Ω) :
    obs f w ε y ω = obs f w ε y ω' ↔
      ∀ b, lpt b ≤ y → val (run f w ε ω) b = val (run f w ε ω') b := by
  constructor
  · intro e b hb
    have := congrArg (fun s : Loc f w y => s.1 ⟨b, hb⟩) e
    simpa only [obs_apply] using this
  · intro h
    exact Subtype.ext (funext fun b => by rw [obs_apply, obs_apply]; exact h b.1 b.2)

/-! ## Extensionality of local forward passes (no data) -/

/-- **A local forward pass at a layer is determined by the activity of that layer.** Below `b` only
non-convergent layers are reached, each computed from its unique predecessor. -/
theorem Loc.ext_layer {b : G.V} {s s' : Loc f w (lpt b)}
    (h : s.1 ⟨b, le_rfl⟩ = s'.1 ⟨b, le_rfl⟩) : s = s' := by
  have key : ∀ {u : Fork G}, R (.orig b) u → ∀ d (hd : u = .orig d) (hdy : lpt d ≤ lpt b),
      s.1 ⟨d, hdy⟩ = s'.1 ⟨d, hdy⟩ := by
    intro u p
    induction p with
    | refl => intro d hd _; cases hd; exact h
    | @tail u₁ u₂ p₁ e ih =>
      intro d hd hdy
      subst hd
      obtain ⟨c, rfl, -⟩ := reach_orig p₁
      have e' : G.adj c d ∧ ¬ Conv d := by simpa [Γ.E] using e
      have hc : lpt c ≤ lpt b := p₁
      have hin : Inner (lpt b) d :=
        ⟨fun hi => hi c e'.1, fun b'' e'' => by rw [pred_unique e'.2 e'' e'.1]; exact hc⟩
      rw [s.2 ⟨d, hdy⟩ hin, s'.2 ⟨d, hdy⟩ hin]
      congr 1
      funext b''
      obtain ⟨b₁, hb₁⟩ := b''
      obtain rfl := pred_unique e'.2 hb₁ e'.1
      exact ih b₁ rfl _
  exact Subtype.ext (funext fun c => key c.2 c.1 rfl c.2)

/-- **A local forward pass at a tang is determined by its restrictions to the tips.** The
restriction map from the tang to the family of its tips is injective. (It need not be surjective:
`TipNet.tang_not_limit`.) -/
theorem Loc.ext_tang {a : G.V} (h : Conv a) {s s' : Loc f w (tang h)}
    (ht : ∀ x (e : G.adj x a), s.res (tip_le_tang h e) = s'.res (tip_le_tang h e)) : s = s' := by
  have tips : ∀ x (e : G.adj x a) c (hc : lpt c ≤ lpt x) (hcT : lpt c ≤ tang h),
      s.1 ⟨c, hcT⟩ = s'.1 ⟨c, hcT⟩ := fun x e c hc _ =>
    congrArg (fun r : Loc f w (lpt x) => r.1 ⟨c, hc⟩) (ht x e)
  have inner_a : Inner (tang h) a := ⟨not_input_of_conv h, fun b' e => tip_le_tang h e⟩
  have ha : s.1 ⟨a, pt_le_tang h⟩ = s'.1 ⟨a, pt_le_tang h⟩ := by
    rw [s.2 ⟨a, pt_le_tang h⟩ inner_a, s'.2 ⟨a, pt_le_tang h⟩ inner_a]
    congr 1
    funext b'
    exact tips b'.1 b'.2 b'.1 le_rfl _
  have below : ∀ {u : Fork G}, R (.orig a) u → ∀ d (hd : u = .orig d) (hdT : lpt d ≤ tang h),
      s.1 ⟨d, hdT⟩ = s'.1 ⟨d, hdT⟩ := by
    intro u p
    induction p with
    | refl => intro d hd _; cases hd; exact ha
    | @tail u₁ u₂ p₁ e ih =>
      intro d hd hdT
      subst hd
      obtain ⟨c, rfl, -⟩ := reach_orig p₁
      have e' : G.adj c d ∧ ¬ Conv d := by simpa [Γ.E] using e
      have hc : lpt c ≤ tang h := (show lpt c ≤ lpt a from p₁).trans (pt_le_tang h)
      have hin : Inner (tang h) d :=
        ⟨fun hi => hi c e'.1, fun b'' e'' => by rw [pred_unique e'.2 e'' e'.1]; exact hc⟩
      rw [s.2 ⟨d, hdT⟩ hin, s'.2 ⟨d, hdT⟩ hin]
      congr 1
      funext b''
      obtain ⟨b₁, hb₁⟩ := b''
      obtain rfl := pred_unique e'.2 hb₁ e'.1
      exact ih b₁ rfl _
  refine Subtype.ext (funext fun ⟨b, hb⟩ => ?_)
  rcases (show R (.tang a h) (.orig b) from hb).cases_head with h' | ⟨u, e, p⟩
  · cases h'
  · cases u with
    | orig a' =>
      have : a = a' := by simpa [Γ.E] using e
      subst this
      exact below p b rfl hb
    | star a' h'' =>
      have : a = a' := by simpa [Γ.E] using e
      subst this
      rcases le_star (show (.orig b : Fork G) ≤ .star a h'' from p) with h₀ | ⟨x, ex, hx⟩
      · cases h₀
      · exact tips x ex b hx hb
    | tang _ _ => simp [Γ.E] at e

/-! ## Read on the data -/

/-- **The state of a layer is its activity**: two samples are in the same state at `b` iff the
network gives them the same activity at `b`. -/
theorem states_layer (b : G.V) (ω ω' : Ω) :
    states f w ε (lpt b) ω ω' ↔ val (run f w ε ω) b = val (run f w ε ω') b := by
  change obs f w ε (lpt b) ω = obs f w ε (lpt b) ω' ↔ _
  refine ⟨fun e => ?_, fun e => Loc.ext_layer f w (by rw [obs_apply, obs_apply]; exact e)⟩
  have := congrArg (fun s : Loc f w (lpt b) => s.1 ⟨b, le_rfl⟩) e
  simpa only [obs_apply] using this

/-- **The two models of the inputs agree.** If each sample `ω` enters through the layer maps `F ω`
(BB §1.4: the maps of the input layers return the sample's inputs, the other layers are `f`), the
forward pass `fwd (F ω)` of `ToposIA.Backprop` is the run of `ω`. So the soft states of
`ToposIA.Trainable`, computed from `fwd (F ω)`, are computed from the very activities whose kernels
are the states (`states_layer`). -/
theorem run_eq_fwd (F : Ω → ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
    (hF : ∀ ω b, ¬ Input b → F ω b = f b) (hin : ∀ ω b (hb : Input b) v ins,
        F ω b v ins = ε ω b hb) (ω : Ω) :
    val (run f w ε ω) = fwd (F ω) w := by
  have hg : GlobalEq f w (fwd (F ω) w) := fun b hb => by rw [fwd_eq, hF ω b hb]
  set s := (sectionsEquiv (f := f) (w := w)).symm ⟨_, hg⟩
  have hs : val s = fwd (F ω) w :=
    congrArg Subtype.val ((sectionsEquiv (f := f) (w := w)).apply_symm_apply ⟨_, hg⟩)
  have hi : inputs s = ε ω := by
    funext b hb
    change val s b = _
    rw [hs, fwd_eq, hin]
  rw [(section_input_unique (f := f) (w := w) (ε ω)).unique (run_inputs f w ε ω) hi, hs]

/-- … hence the states of a layer are the kernel of the absorbed forward pass at that layer. -/
theorem states_layer_fwd (F : Ω → ∀ b, W b → (∀ b' : {b' // G.adj b' b}, E b'.1) → E b)
    (hF : ∀ ω b, ¬ Input b → F ω b = f b) (hin : ∀ ω b (hb : Input b) v ins, F ω b v ins = ε ω b hb)
    (b : G.V) (ω ω' : Ω) : states f w ε (lpt b) ω ω' ↔ fwd (F ω) w b = fwd (F ω') w b := by
  rw [states_layer, run_eq_fwd f w ε F hF hin, run_eq_fwd f w ε F hF hin]

/-- **Gluing at a merge.** Two samples that look the same at every tip of `a` look the same at the
tang of `a`. -/
theorem obs_tang_eq_of_tips {a : G.V} (h : Conv a) {ω ω' : Ω}
    (ht : ∀ x, G.adj x a → obs f w ε (lpt x) ω = obs f w ε (lpt x) ω') :
    obs f w ε (tang h) ω = obs f w ε (tang h) ω' :=
  Loc.ext_tang f w h fun x e => by rw [← obs_res, ← obs_res]; exact ht x e

/-- **The states of a tang are the meet of the states of its tips.** -/
theorem states_tang {a : G.V} (h : Conv a) (ω ω' : Ω) :
    states f w ε (tang h) ω ω' ↔ ∀ x, G.adj x a → states f w ε (lpt x) ω ω' :=
  ⟨fun hT _ e => states_mono f w ε (tip_le_tang h e) hT, obs_tang_eq_of_tips f w ε h⟩

/-- For a merge of exactly two branches `t₁, t₂`, the states of the tang are `states t₁ ⊓ states
t₂`. -/
theorem states_tang_two {a t₁ t₂ : G.V} (h : Conv a) (ht : ∀ x, G.adj x a ↔ x = t₁ ∨ x = t₂) :
    states f w ε (tang h) = states f w ε (lpt t₁) ⊓ states f w ε (lpt t₂) := by
  ext ω ω'
  rw [Setoid.inf_iff_and, states_tang]
  constructor
  · intro H; exact ⟨H t₁ ((ht t₁).2 (.inl rfl)), H t₂ ((ht t₂).2 (.inr rfl))⟩
  · rintro ⟨h₁, h₂⟩ _ e
    rcases (ht _).1 e with rfl | rfl
    exacts [h₁, h₂]

section Information

open VigneauxSite

variable [Fintype Ω]

/-- **Entropy at a merge of two branches**: `H(A) = H(t₁) + H(t₂ | t₁)`. -/
theorem entropy_tang_two {a t₁ t₂ : G.V} (h : Conv a) (ht : ∀ x, G.adj x a ↔ x = t₁ ∨ x = t₂)
    {p : Ω → ℝ} (hp : IsLaw p) :
    Hs p (states f w ε (tang h)) =
      Hs p (states f w ε (lpt t₁)) +
        act p (states f w ε (lpt t₁)) fun q => Hs q (states f w ε (lpt t₂)) := by
  rw [states_tang_two f w ε h ht]
  exact network_cocycle f w ε hp _ _

/-- **Information at a merge of two branches**: what the tang knows about a label is what the two
branches know jointly; in particular at least what each branch knows. -/
theorem mutualInfo_tang {a t₁ t₂ : G.V} (h : Conv a) (ht : ∀ x, G.adj x a ↔ x = t₁ ∨ x = t₂)
    {p : Ω → ℝ} (hp : IsLaw p) (L : Setoid Ω) :
    mutualInfo p (states f w ε (tang h)) L =
      mutualInfo p (states f w ε (lpt t₁) ⊓ states f w ε (lpt t₂)) L ∧
    max (mutualInfo p (states f w ε (lpt t₁)) L) (mutualInfo p (states f w ε (lpt t₂)) L) ≤
      mutualInfo p (states f w ε (tang h)) L := by
  refine ⟨by rw [states_tang_two f w ε h ht], max_le ?_ ?_⟩
  · exact mutualInfo_monotone f w ε hp L (tip_le_tang h ((ht t₁).2 (.inl rfl)))
  · exact mutualInfo_monotone f w ε hp L (tip_le_tang h ((ht t₂).2 (.inr rfl)))

end Information

end Γ
