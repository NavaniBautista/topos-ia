/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Lewis

/-!
# Prop B.1 (Lewis) for every finite rooted tree

BB p. 125: "a tree in the direction described in theorem 1.2 corresponds to a ring with a unique
maximal ideal, i.e. a local ring". This file proves that **every finite rooted tree, ordered with
the root on top, is the prime spectrum of a local ring**. With `Spectrum.Realizable.sum`, so is
every finite forest. The construction is the one the paper attributes to Lewis (1973), by recursion
on the tree, with two operations:

* `wedgeN` (*joining several maximal points*): for local rings `Rᵢ` with residue maps `eᵢ` onto the
  same field `k`, the fibre product `k ×_k ∏ᵢ Rᵢ = {(a, (rᵢ)) | eᵢ rᵢ = a}` has spectrum
  `WithTop (Σᵢ Spec Rᵢ ∖ 𝔪ᵢ)`: all the closed points are glued into one. For `n = 0` it is `k`, a
  point.
* `addTop` (*gluing along an open subset*, D+M): if `P` is realized by a local ring with residue
  field `k((x))`, then `WithTop P` is realized by `V ×_{k((x))} k[[x]]` with residue field `k`. This
  uses `Lewis.dm`.

`tree_localOver`: for every finite rooted tree `t` (`T`, children indexed by `Fin n`) and every
field `F`, the poset of vertices of `t` (prefix order on addresses) is realized by a local ring with
residue field `F`. The induction changes the field at each level (`F`, then `F((x))` for the
children), so the tower of fields `ℚ ⊂ ℚ((x₁)) ⊂ ℚ((x₁))((x₂)) ⊂ ⋯` of Example III appears by
itself.
-/

open IsLocalRing PowerSeries

namespace Lewis

/-! ## Local rings over a field -/

/-- `P` is the spectrum of a local ring `R` whose residue map onto `k` is `e`. -/
def LocalOver (k : Type) [Field k] (P : Type) [PartialOrder P] : Prop :=
  ∃ (R : Type) (_ : CommRing R) (e : R →+* k), Function.Surjective e ∧
    (∀ Q : PrimeSpectrum R, Q.asIdeal ≤ RingHom.ker e) ∧ Nonempty (PrimeSpectrum R ≃o P)

lemma LocalOver.congr {k P P' : Type} [Field k] [PartialOrder P] [PartialOrder P']
    (h : LocalOver k P) (φ : P ≃o P') : LocalOver k P' := by
  obtain ⟨R, _, e, he, hl, ⟨ψ⟩⟩ := h
  exact ⟨R, inferInstance, e, he, hl, ⟨ψ.trans φ⟩⟩

/-- The closed point is the greatest prime, so an order isomorphism sends it to `⊤`. -/
lemma closed_top {R k X : Type} [CommRing R] [Field k] [PartialOrder X] [OrderTop X] {e : R →+* k}
    (hloc : ∀ Q : PrimeSpectrum R, Q.asIdeal ≤ RingHom.ker e) (φ : PrimeSpectrum R ≃o X) :
    φ (closedPt e) = ⊤ :=
  top_le_iff.1 ((φ.apply_symm_apply ⊤).symm.le.trans (φ.monotone (hloc _)))

lemma ne_closed_iff {R k X : Type} [CommRing R] [Field k] [PartialOrder X]
    [OrderTop X] {e : R →+* k}
    (hloc : ∀ Q : PrimeSpectrum R, Q.asIdeal ≤ RingHom.ker e) (φ : PrimeSpectrum R ≃o X)
    (Q : PrimeSpectrum R) : Q.asIdeal ≠ RingHom.ker e ↔ φ Q ≠ ⊤ := by
  rw [← closed_top hloc φ, Ne, Ne, φ.apply_eq_iff_eq]
  exact ⟨fun h h' => h (h' ▸ rfl), fun h h' => h (PrimeSpectrum.ext h')⟩

/-- `Spec R ∖ {𝔪} ≃o X` when `Spec R ≃o WithTop X`. -/
noncomputable def punctTop {R k X : Type} [CommRing R] [Field k] [PartialOrder X] {e : R →+* k}
    (hloc : ∀ Q : PrimeSpectrum R, Q.asIdeal ≤ RingHom.ker e) (φ : PrimeSpectrum R ≃o WithTop X) :
    Punct e ≃o X where
  toFun Q := (φ Q.1).untop ((ne_closed_iff hloc φ Q.1).1 Q.2)
  invFun x := ⟨φ.symm x, (ne_closed_iff hloc φ _).2 (by simp)⟩
  left_inv Q := Subtype.ext (by simp)
  right_inv x := by simp
  map_rel_iff' {a b} := by
    change (φ a.1).untop _ ≤ (φ b.1).untop _ ↔ a ≤ b
    rw [← WithTop.coe_le_coe, WithTop.coe_untop, WithTop.coe_untop, φ.le_iff_le]
    rfl

/-- Order isomorphisms on the summands of a disjoint sum. -/
def sigmaIso {ι : Type} {α β : ι → Type} [∀ i, PartialOrder (α i)] [∀ i, PartialOrder (β i)]
    (f : ∀ i, α i ≃o β i) : (Σ i, α i) ≃o (Σ i, β i) where
  toEquiv := Equiv.sigmaCongrRight fun i => (f i).toEquiv
  map_rel_iff' {a b} := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    by_cases h : i = j
    · subst h
      simp only [Equiv.sigmaCongrRight_apply, Sigma.mk_le_mk_iff]
      exact (f i).le_iff_le
    · simp only [Equiv.sigmaCongrRight_apply, Sigma.le_def]
      exact ⟨fun ⟨e, _⟩ => absurd e h, fun ⟨e, _⟩ => absurd e h⟩

/-! ## Joining several maximal points -/

section WedgeN

variable {k : Type} [Field k] {n : ℕ} {R : Fin n → Type} [∀ i, CommRing (R i)]
  (e : ∀ i, R i →+* k)

/-- The fibre product `k ×_k ∏ᵢ Rᵢ = {(a, (rᵢ)) | eᵢ rᵢ = a}`. -/
def pbN : Subring (k × ∀ i, R i) where
  carrier := {x | ∀ i, e i (x.2 i) = x.1}
  mul_mem' {x y} hx hy i := by simp [hx i, hy i]
  one_mem' i := by simp
  add_mem' {x y} hx hy i := by simp [hx i, hy i]
  zero_mem' i := by simp
  neg_mem' {x} hx i := by simp [hx i]

/-- The residue map `(a, r) ↦ a`. -/
def π₀ : pbN e →+* k := (RingHom.fst _ _).comp (pbN e).subtype

/-- The `i`-th projection. -/
def πi (i : Fin n) :
    pbN e →+* R i := (Pi.evalRingHom R i).comp ((RingHom.snd _ _).comp (pbN e).subtype)

variable {e}

lemma pbN_mem (x : pbN e) (i : Fin n) : e i (x.1.2 i) = x.1.1 := x.2 i

lemma π₀_surj (he : ∀ i, Function.Surjective (e i)) : Function.Surjective (π₀ e) := fun a =>
  ⟨⟨(a, fun j => Function.surjInv (he j) a), fun j => Function.surjInv_eq (he j) a⟩, rfl⟩

lemma πi_surj (he : ∀ i, Function.Surjective (e i)) (i : Fin n) : Function.Surjective (πi e i) :=
  fun r => by
    classical
    refine ⟨⟨(e i r, Function.update (fun j => Function.surjInv (he j) (e i r)) i r),
        fun j => ?_⟩, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h, Function.surjInv_eq (he j)]
    · simp [πi]

open Classical in
/-- `(0, sᵢ)` supported at `i`, for `s ∈ 𝔪ᵢ`. -/
noncomputable def ιN (i : Fin n) {s : R i} (hs : s ∈ RingHom.ker (e i)) : pbN e :=
  ⟨(0, Pi.single i s), fun j => by
    by_cases h : j = i
    · subst h; simpa using RingHom.mem_ker.1 hs
    · simp [h]⟩

lemma ιN_mul {i j : Fin n} (hij : i ≠ j) {s : R i} {t : R j} (hs : s ∈ RingHom.ker (e i))
    (ht : t ∈ RingHom.ker (e j)) : ιN i hs * ιN j ht = 0 := by
  classical
  refine Subtype.ext (Prod.ext (by simp [ιN]) (funext fun l => ?_))
  change Pi.single i s l * Pi.single j t l = 0
  by_cases hl : l = i
  · subst hl; simp [hij]
  · simp [hl]

lemma decomp (x : pbN e) (hx : x.1.1 = 0) :
    x = ∑ i, ιN i (show x.1.2 i ∈ RingHom.ker (e i) from (pbN_mem x i).trans hx) := by
  classical
  refine Subtype.ext (Prod.ext ?_ (funext fun j => ?_))
  · simp [ιN, hx, Prod.fst_sum]
  · simp [ιN, Prod.snd_sum, Finset.sum_apply]

variable (hloc : ∀ i (Q : PrimeSpectrum (R i)), Q.asIdeal ≤ RingHom.ker (e i))

/-- The map `WithTop (Σᵢ Spec Rᵢ ∖ 𝔪ᵢ) → Spec (k ×_k ∏ Rᵢ)`. -/
def ψN : WithTop (Σ i, Punct (e i)) → PrimeSpectrum (pbN e)
  | none => closedPt (π₀ e)
  | some ⟨i, Q⟩ => PrimeSpectrum.comap (πi e i) Q.1

include hloc in
lemma ψN_le_top (a : WithTop (Σ i, Punct (e i))) : ψN a ≤ ψN ⊤ := by
  rcases a with _ | ⟨i, Q⟩
  · exact le_rfl
  · intro x hx
    change π₀ e x = 0
    exact (pbN_mem x i).symm.trans (RingHom.mem_ker.1 (hloc i Q.1 hx))

include hloc in
lemma ψN_le (he : ∀ i, Function.Surjective (e i)) (a b : WithTop (Σ i, Punct (e i))) :
    ψN a ≤ ψN b ↔ a ≤ b := by
  classical
  induction b using WithTop.recTopCoe with
  | top => exact iff_of_true (ψN_le_top hloc a) le_top
  | coe b =>
    obtain ⟨j, Q'⟩ := b
    induction a using WithTop.recTopCoe with
    | top =>
      refine iff_of_false (fun h => ?_) (WithTop.not_top_le_coe _)
      obtain ⟨t, ht, htQ⟩ := exists_not_mem (hloc j) Q'
      have h' : ιN j ht ∈ (PrimeSpectrum.comap (πi e j) Q'.1).asIdeal :=
        h (show ιN j ht ∈ (closedPt (π₀ e)).asIdeal by simp [closedPt, π₀, ιN])
      have h'' : (Pi.single j t : ∀ l, R l) j ∈ Q'.1.asIdeal := h'
      exact htQ (by simpa using h'')
    | coe a =>
      obtain ⟨i, Q⟩ := a
      rw [WithTop.coe_le_coe]
      by_cases hij : i = j
      · subst hij
        rw [Sigma.mk_le_mk_iff]
        exact (comap_surj_le (πi_surj he i) _ _).trans Subtype.coe_le_coe
      · refine iff_of_false (fun h => ?_) (fun h => hij (Sigma.le_def.1 h).1)
        obtain ⟨t, ht, htQ⟩ := exists_not_mem (hloc j) Q'
        have hmem : ιN j ht ∈ (ψN (e := e) (some ⟨i, Q⟩)).asIdeal := by
          change (Pi.single j t : ∀ l, R l) i ∈ Q.1.asIdeal
          simp [hij, Q.1.asIdeal.zero_mem]
        have h' : ιN j ht ∈ (PrimeSpectrum.comap (πi e j) Q'.1).asIdeal := h hmem
        have h'' : (Pi.single j t : ∀ l, R l) j ∈ Q'.1.asIdeal := h'
        exact htQ (by simpa using h'')

lemma ψN_surj (he : ∀ i, Function.Surjective (e i)) : Function.Surjective (ψN (e := e)) := by
  classical
  intro P
  have := P.isPrime
  by_cases hA : ∀ i (s : R i) (hs : s ∈ RingHom.ker (e i)), ιN i hs ∈ P.asIdeal
  · refine ⟨⊤, PrimeSpectrum.ext ?_⟩
    have hmax : (RingHom.ker (π₀ e)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (π₀_surj he)
    refine (hmax.eq_of_le P.isPrime.ne_top fun x hx => ?_)
    rw [decomp x hx]
    exact Ideal.sum_mem _ fun i _ => hA i _ _
  obtain ⟨i, s, hs, hsP⟩ : ∃ i s, ∃ hs : s ∈ RingHom.ker (e i), ιN i hs ∉ P.asIdeal := by
    by_contra h
    exact hA fun i s hs => by_contra fun h' => h ⟨i, s, hs, h'⟩
  have hker : RingHom.ker (πi e i) ≤ P.asIdeal := fun x hx => by
    have hxi : x.1.2 i = 0 := hx
    have hx0 : x.1.1 = 0 := (pbN_mem x i).symm.trans (by rw [hxi, map_zero])
    rw [decomp x hx0]
    refine Ideal.sum_mem _ fun j _ => ?_
    by_cases hj : j = i
    · have hz : x.1.2 j = 0 := hj ▸ hxi
      have : ιN j (show x.1.2 j ∈ RingHom.ker (e j) from (pbN_mem x j).trans hx0) = 0 :=
        Subtype.ext (Prod.ext rfl (by simp [ιN, hz]))
      rw [this]; exact P.asIdeal.zero_mem
    · exact (P.isPrime.mem_or_mem ((ιN_mul hj _ hs) ▸ P.asIdeal.zero_mem)).resolve_right hsP
  obtain ⟨q, rfl⟩ := comap_of_ker_le (πi_surj he i) P hker
  have hq : q.asIdeal ≠ RingHom.ker (e i) := fun hq => hsP <| by
    change πi e i (ιN i hs) ∈ q.asIdeal
    rw [hq]; simpa [πi, ιN] using hs
  exact ⟨some ⟨i, ⟨q, hq⟩⟩, rfl⟩

variable (he : ∀ i, Function.Surjective (e i))

/-- **Joining several maximal points**: `Spec(k ×_k ∏ᵢ Rᵢ) ≃o WithTop (Σᵢ Spec Rᵢ ∖ 𝔪ᵢ)`. -/
noncomputable def wedgeN : PrimeSpectrum (pbN e) ≃o WithTop (Σ i, Punct (e i)) :=
  (isoOf _ (ψN_le hloc he) (ψN_surj he)).symm

include hloc he in
/-- The fibre product is local, with residue map `π₀`. -/
lemma wedgeN_local (P : PrimeSpectrum (pbN e)) : P.asIdeal ≤ RingHom.ker (π₀ e) := by
  obtain ⟨a, rfl⟩ := ψN_surj he P
  exact ψN_le_top hloc a

end WedgeN

/-- **Closure under joining maximal points.** -/
theorem LocalOver.join {k : Type} [Field k] {n : ℕ} {X : Fin n → Type} [∀ i, PartialOrder (X i)]
    (h : ∀ i, LocalOver k (WithTop (X i))) : LocalOver k (WithTop (Σ i, X i)) := by
  choose R inst e he hl hφ using h
  exact ⟨pbN e, inferInstance, π₀ e, π₀_surj he, wedgeN_local hl he,
    ⟨(wedgeN hl he).trans (OrderIso.withTopCongr (sigmaIso fun i => punctTop (hl i) (hφ i).some))⟩⟩

/-! ## Adding a maximal point (D+M with `k[[x]] ⊂ k((x))`) -/

section AddTop

variable {V D k k' : Type} [CommRing V] [CommRing D] [Field k] [Field k']
    {g : V →+* k} {ι : D →+* k}
  (hg : Function.Surjective g) (hloc : ∀ Q : PrimeSpectrum V, Q.asIdeal ≤ RingHom.ker g)
  (hι : Function.Injective ι) {h : D →+* k'} (hD : ∀ p : PrimeSpectrum D, p.asIdeal ≤ RingHom.ker h)

include hg hloc hι hD in
/-- `V ×_k D` is local when `D` is, with residue map `h ∘ π_D`. -/
lemma dm_local (P : PrimeSpectrum (pb g ι)) : P.asIdeal ≤ RingHom.ker (h.comp (p₂ g ι)) := by
  obtain ⟨a, rfl⟩ := ψdm_surj (ι := ι) hg P
  rcases a with Q | p
  · exact U_le_Z hloc hι Q (closedPt h)
  · exact comap_mono' _ (show p ≤ closedPt h from hD p)

end AddTop

lemma ps_cases (F : Type) [Field F] (p : PrimeSpectrum F⟦X⟧) :
    p.asIdeal = ⊥ ∨ p.asIdeal = RingHom.ker (constantCoeff : F⟦X⟧ →+* F) := by
  by_cases h : p.asIdeal = RingHom.ker (constantCoeff : F⟦X⟧ →+* F)
  · exact .inr h
  · exact .inl (ps_punct F ⟨p, h⟩)

open Classical in
/-- `(Spec V ∖ 𝔪) ⊕ₗ Spec k[[x]] → WithTop P`: the generic point of `k[[x]]` replaces `𝔪`. -/
noncomputable def addTopMap {V k P : Type} [CommRing V] [Field k] [PartialOrder P]
    (F : Type) [Field F]
    {g : V →+* k} (φ : PrimeSpectrum V ≃o P) [OrderTop P] :
    Punct g ⊕ PrimeSpectrum F⟦X⟧ → WithTop P
  | .inl Q => ((φ Q.1 : P) : WithTop P)
  | .inr p => if p.asIdeal = ⊥ then ((⊤ : P) : WithTop P) else ⊤

/-- **Closure under adding a maximal point.** -/
theorem LocalOver.addTop {F P : Type} [Field F] [PartialOrder P] [OrderTop P]
    (hP : LocalOver (LaurentSeries F) P) : LocalOver F (WithTop P) := by
  classical
  obtain ⟨V, _, g, hg, hloc, ⟨φ⟩⟩ := hP
  have hι : Function.Injective (HahnSeries.ofPowerSeries ℤ F) := HahnSeries.ofPowerSeries_injective
  have hm : RingHom.ker (constantCoeff : F⟦X⟧ →+* F) ≠ ⊥ := ps_ker_ne_bot F
  let f : Punct g ⊕ₗ PrimeSpectrum F⟦X⟧ → WithTop P := fun a => addTopMap F (g := g) φ (ofLex a)
  have hle : ∀ a b, f a ≤ f b ↔ a ≤ b := by
    intro a b
    rcases a with Q₁ | p₁ <;> rcases b with Q₂ | p₂
    · change ((φ Q₁.1 : P) : WithTop P) ≤ ((φ Q₂.1 : P) : WithTop P) ↔ _
      rw [WithTop.coe_le_coe, φ.le_iff_le]
      exact Subtype.coe_le_coe.trans Sum.Lex.inl_le_inl_iff.symm
    · refine iff_of_true ?_ (Sum.Lex.inl_le_inr _ _)
      change ((φ Q₁.1 : P) : WithTop P) ≤ (if p₂.asIdeal = ⊥ then ((⊤ : P) : WithTop P) else ⊤)
      split_ifs
      · exact WithTop.coe_le_coe.2 le_top
      · exact le_top
    · refine iff_of_false ?_ Sum.Lex.not_inr_le_inl
      change ¬ (if p₁.asIdeal = ⊥ then ((⊤ : P) : WithTop P) else ⊤) ≤ ((φ Q₂.1 : P) : WithTop P)
      split_ifs
      · intro h
        exact (ne_closed_iff hloc φ Q₂.1).1 Q₂.2 (top_le_iff.1 (WithTop.coe_le_coe.1 h))
      · exact WithTop.not_top_le_coe _
    · refine Iff.trans ?_ Sum.Lex.inr_le_inr_iff.symm
      rw [← PrimeSpectrum.asIdeal_le_asIdeal]
      change (if p₁.asIdeal = ⊥ then ((⊤ : P) : WithTop P) else ⊤) ≤
        (if p₂.asIdeal = ⊥ then ((⊤ : P) : WithTop P) else ⊤) ↔ _
      rcases ps_cases F p₁ with h₁ | h₁ <;> rcases ps_cases F p₂ with h₂ | h₂ <;>
        simp only [h₁, h₂, if_pos, if_neg hm, le_refl, bot_le, le_top]
      exact iff_of_false (WithTop.not_top_le_coe _) (fun h => hm (le_bot_iff.1 h))
  have hs : Function.Surjective f := by
    intro y
    induction y using WithTop.recTopCoe with
    | top => exact ⟨toLex (.inr (closedPt (constantCoeff : F⟦X⟧ →+* F))), by
        simp [f, addTopMap, closedPt, hm]⟩
    | coe x =>
      by_cases hx : x = ⊤
      · exact ⟨toLex (.inr ⟨⊥, Ideal.isPrime_bot⟩), by simp [f, addTopMap, hx]⟩
      · exact ⟨toLex (.inl ⟨φ.symm x, (ne_closed_iff hloc φ _).2 (by simpa using hx)⟩),
          by simp [f, addTopMap]⟩
  exact ⟨pb g (HahnSeries.ofPowerSeries ℤ F), inferInstance,
    (constantCoeff : F⟦X⟧ →+* F).comp (p₂ _ _), (ps_surj F).comp (p₂_surj _ _ hg),
    dm_local hg hloc hι (ps_loc F), ⟨(dm hg hloc hι).trans (isoOf f hle hs)⟩⟩

/-! ## Finite rooted trees -/

/-- Finite rooted trees: a node with `n` children. -/
inductive T
  | node (n : ℕ) (c : Fin n → T)

/-- Valid addresses (paths from the root). -/
def valid : T → List ℕ → Prop
  | _, [] => True
  | .node n c, i :: p => ∃ h : i < n, valid (c ⟨i, h⟩) p

/-- The vertices of a tree, ordered with the root on top: `v ≤ w` iff `w` is an ancestor of `v`. -/
def Vert (t : T) := {p : List ℕ // valid t p}

instance (t : T) : PartialOrder (Vert t) where
  le a b := b.1 <+: a.1
  le_refl a := List.prefix_refl _
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm a b h₁ h₂ := Subtype.ext (h₂.eq_of_length (le_antisymm h₂.length_le h₁.length_le))

instance (t : T) : OrderTop (Vert t) where
  top := ⟨[], by cases t; trivial⟩
  le_top a := List.nil_prefix

/-- A node is its children's trees with a new top. -/
def nodeMap (n : ℕ) (c : Fin n → T) : WithTop (Σ i, Vert (c i)) → Vert (.node n c)
  | none => ⟨[], trivial⟩
  | some ⟨i, p⟩ => ⟨i.1 :: p.1, ⟨i.2, p.2⟩⟩

lemma nodeMap_le (n : ℕ) (c : Fin n → T) (a b : WithTop (Σ i, Vert (c i))) :
    nodeMap n c a ≤ nodeMap n c b ↔ a ≤ b := by
  induction b using WithTop.recTopCoe with
  | top => exact iff_of_true List.nil_prefix le_top
  | coe b =>
    obtain ⟨j, q⟩ := b
    induction a using WithTop.recTopCoe with
    | top =>
      refine iff_of_false (fun h => ?_) (WithTop.not_top_le_coe _)
      exact List.cons_ne_nil _ _ (List.prefix_nil.1 h)
    | coe a =>
      obtain ⟨i, p⟩ := a
      rw [WithTop.coe_le_coe]
      change j.1 :: q.1 <+: i.1 :: p.1 ↔ _
      rw [List.cons_prefix_cons]
      by_cases hij : i = j
      · subst hij
        rw [Sigma.mk_le_mk_iff]
        exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      · exact iff_of_false (fun h => hij (Fin.ext h.1.symm)) (fun h => hij (Sigma.le_def.1 h).1)

lemma nodeMap_surj (n : ℕ) (c : Fin n → T) : Function.Surjective (nodeMap n c) := by
  rintro ⟨_ | ⟨i, p⟩, hv⟩
  · exact ⟨⊤, rfl⟩
  · obtain ⟨hi, hp⟩ := hv
    exact ⟨some ⟨⟨i, hi⟩, ⟨p, hp⟩⟩, rfl⟩

/-- **Lewis for rooted trees** (BB App. B): for every finite rooted tree `t` and every field `F`,
the poset of vertices of `t` (root on top) is the spectrum of a local ring with residue field `F`.
-/
theorem tree_localOver : ∀ (t : T) (F : Type) [Field F], LocalOver F (Vert t)
  | .node n c, F, _ =>
    (LocalOver.join fun i => (tree_localOver (c i) (LaurentSeries F)).addTop).congr
      (isoOf _ (nodeMap_le n c) (nodeMap_surj n c))

/-- **Prop B.1 for trees**: every finite rooted tree is a prime spectrum. -/
theorem realizable_tree (t : T) : Spectrum.Realizable (Vert t) := by
  obtain ⟨R, _, -, -, -, h⟩ := tree_localOver t ℚ
  exact ⟨R, inferInstance, h⟩

/-- **Prop B.1 for forests**: finite disjoint unions of rooted trees are prime spectra. -/
theorem realizable_forest (t s : T) : Spectrum.Realizable (Vert t ⊕ Vert s) :=
  (realizable_tree t).sum (realizable_tree s)

end Lewis
