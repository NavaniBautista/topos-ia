/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin §2.2–2.4: fibrations, open morphisms and lifting

* **Lemma 2.8** (`lemma_2_8`): a canonical trivial fibration of `Cat` (surjective on objects, full
  and faithful) is a Grothendieck fibration.
* **Lemma 2.3** (`lemma_2_3`): for a (pre)fibration `p : 𝒳 → 𝒮`, the inverse image of the
  subterminal objects (down-closed sets of objects, the frame `Ω` of the presheaf topos) commutes
  with the Heyting implication. This is what "open morphism" means at the level of `Ω` (Johnstone,
  *Elephant* C3.1). The hypothesis is needed: `lemma_2_3_needs_fibration`. Also Frobenius
  reciprocity `p_!(S ∩ p*T) = p_!S ∩ T` (`frobenius_sieves`).
* **Prop 2.2** (`prop_2_2`, `open_iff_frobenius`): for an inverse image `f*` between Heyting
  algebras that preserves `∧` and has a left adjoint `f_!`, Frobenius reciprocity holds iff `f*`
  preserves `⇒`. Then `f*` transports `∧`, `⇒`, `¬` (if `f* ⊥ = ⊥`) and `∃_{f}`: the propositional
  and existential calculus of a layer can be read in a deeper layer.
* **Thm 2.3, Σ part** (`isFibered_comp`): geometric (Grothendieck) fibrations compose, so `Σ_f`
  preserves them.
* **Thm 2.3, Π part** (`lift_factorization`, `lift_factorization_connected`): a fibration lifts
  factorizations, and the lifts form a connected category (it is a Conduché functor). By the
  Giraud–Conduché theorem this makes pullback have a right adjoint `Π_f`. That last step, and the
  Martin-Löf semantics, are not formalized.
* **Prop 2.3** (`prop_2_3`): if each point `x` gives an adjunction `L_x ⊣ ev_x` whose left adjoint
  sends the trivial cofibrations of `M` to trivial cofibrations of the left (injective) structure
  ("sufficiently many points"), then every left fibration is a fibration in each fibre. The dual
  statement holds for right cofibrations (`prop_2_3_dual`).
-/

open CategoryTheory

namespace Fibrations

variable {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮]

/-- **Lemma 2.8** (p. 41): a functor that is surjective on objects, full and faithful (a trivial
fibration of the canonical model structure on `Cat`) is a Grothendieck fibration. Every morphism has
a strongly cartesian lift: the unique preimage. -/
theorem lemma_2_8 (p : 𝒳 ⥤ 𝒮) [p.Full] [p.Faithful] (hp : ∀ R : 𝒮, ∃ b : 𝒳, p.obj b = R) :
    p.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
  obtain ⟨b, hb⟩ := hp R
  refine ⟨b, p.preimage (eqToHom hb ≫ f), ?_⟩
  have hφ : p.IsHomLift f (p.preimage (eqToHom hb ≫ f)) :=
    IsHomLift.of_fac' p f _ hb rfl (by simp)
  refine ⟨fun g φ' _ => ?_⟩
  refine ⟨p.preimage (g ≫ eqToHom hb.symm), ⟨IsHomLift.of_fac' p g _ rfl hb (by simp), ?_⟩, ?_⟩
  · apply p.map_injective
    simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    exact IsHomLift.eq_of_isHomLift p (g ≫ f) φ'
  · rintro χ ⟨hχ, -⟩
    apply p.map_injective
    simp only [Functor.map_preimage]
    rw [IsHomLift.fac' p g χ]; simp

/-! ## Lemma 2.3: fibrations are open at the level of subterminal objects -/

/-- The subterminal objects of the presheaf topos on `𝒮`: down-closed sets of objects. -/
def IsDown (S : Set 𝒮) : Prop := ∀ ⦃x y : 𝒮⦄ (_ : x ⟶ y), y ∈ S → x ∈ S

/-- The Heyting implication of down-closed sets: `x ∈ S ⇒ T` iff every `y → x` in `S` is in `T`. -/
def himp (S T : Set 𝒮) : Set 𝒮 := {x | ∀ ⦃y⦄ (_ : y ⟶ x), y ∈ S → y ∈ T}

/-- `p_!`: the down-closure of the image. -/
def pushDown (p : 𝒳 ⥤ 𝒮) (S : Set 𝒳) : Set 𝒮 := {x | ∃ s ∈ S, Nonempty (x ⟶ p.obj s)}

/-- `p_! ⊣ p^*` on down-closed sets. -/
theorem pushDown_subset_iff (p : 𝒳 ⥤ 𝒮) {S : Set 𝒳} {T : Set 𝒮} (hT : IsDown T) :
    pushDown p S ⊆ T ↔ S ⊆ p.obj ⁻¹' T :=
  ⟨fun h s hs => h ⟨s, hs, ⟨𝟙 _⟩⟩, fun h _ ⟨_, hs, ⟨g⟩⟩ => hT g (h hs)⟩

/-- **Lemma 2.3** (p. 29): for a prefibration `p`, `p^*` commutes with the Heyting implication of
subterminal objects. Inverse image along a fibration is open. -/
theorem lemma_2_3 (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered] (S T : Set 𝒮) :
    p.obj ⁻¹' himp S T = himp (p.obj ⁻¹' S) (p.obj ⁻¹' T) := by
  ext a
  refine ⟨fun h b ψ hb => h (p.map ψ) hb, fun h y g hy => ?_⟩
  obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian p rfl g
  have hb : p.obj b = y := IsHomLift.domain_eq p g φ
  have := h φ (show p.obj b ∈ S from hb ▸ hy)
  exact hb ▸ this

/-- Frobenius reciprocity for a prefibration: `p_!(S ∩ p^*T) = p_!S ∩ T` (S down-closed). -/
theorem frobenius_sieves (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered] {S : Set 𝒳} (hS : IsDown S)
    {T : Set 𝒮} (hT : IsDown T) : pushDown p (S ∩ p.obj ⁻¹' T) = pushDown p S ∩ T := by
  ext x
  refine ⟨fun ⟨s, ⟨hs, ht⟩, ⟨g⟩⟩ => ⟨⟨s, hs, ⟨g⟩⟩, hT g ht⟩, fun ⟨⟨s, hs, ⟨g⟩⟩, hx⟩ => ?_⟩
  obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian p rfl g
  have hb : p.obj b = x := IsHomLift.domain_eq p g φ
  exact ⟨b, ⟨hS φ hs, show p.obj b ∈ T from hb ▸ hx⟩, ⟨eqToHom hb.symm⟩⟩

/-- The fibration hypothesis of Lemma 2.3 is needed: for the inclusion of the object `1` into the
poset `0 < 1` (not a fibration), take `S = {0}` and `T = ∅`. Then `p^*(S ⇒ T) = ∅` but
`p^*S ⇒ p^*T = {1}`. -/
theorem lemma_2_3_needs_fibration :
    let p : Discrete Unit ⥤ Fin 2 := Discrete.functor fun _ => (1 : Fin 2)
    p.obj ⁻¹' himp ({0} : Set (Fin 2)) ∅ ≠ himp (p.obj ⁻¹' {0}) (p.obj ⁻¹' ∅) := by
  intro p h
  have h1 : (⟨()⟩ : Discrete Unit) ∈ himp (p.obj ⁻¹' ({0} : Set (Fin 2))) (p.obj ⁻¹' ∅) :=
    fun y _ hy => by simp [p] at hy
  rw [← h] at h1
  exact h1 (homOfLE (by decide : (0 : Fin 2) ≤ 1)) rfl

/-! ## Prop 2.2: open morphisms transport the predicate calculus -/

section Heyting

variable {α β : Type*} [HeytingAlgebra α] [HeytingAlgebra β]

/-- **Prop 2.2 / Joyal–Tierney**: let `f^* : β → α` preserve `∧`, with a left adjoint `f_! ⊣ f^*`.
Then Frobenius reciprocity `f_!(a ∧ f^*b) = f_!a ∧ b` holds iff `f^*` preserves `⇒`. -/
theorem open_iff_frobenius {f : β → α} {g : α → β} (gc : GaloisConnection g f)
    (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) :
    (∀ a b, g (a ⊓ f b) = g a ⊓ b) ↔ ∀ b c, f (b ⇨ c) = f b ⇨ f c := by
  constructor
  · intro hfr b c
    refine le_antisymm (le_himp_iff.2 (by rw [← hinf]; exact gc.monotone_u himp_inf_le)) ?_
    exact gc.le_u (le_himp_iff.2 (by
      rw [← hfr]; exact (gc.monotone_l (le_himp_iff.1 le_rfl)).trans (gc.l_u_le c)))
  · intro hhimp a b
    refine le_antisymm (le_inf (gc.monotone_l inf_le_left) ?_) ?_
    · exact (gc.monotone_l inf_le_right).trans (gc.l_u_le b)
    · rw [← le_himp_iff]
      refine gc.l_le ?_
      rw [hhimp]; exact le_himp_iff.2 (gc.le_u_l _)

/-- **Prop 2.2 (i)**: an open `f^*` preserving `⊥` commutes with `∧`, `⇒`, `¬`, and its left adjoint
`f_!` (the existential quantifier along `f`) satisfies Frobenius. So all of these operations can be
read in the deeper layer. -/
theorem prop_2_2 {f : β → α} {g : α → β} (gc : GaloisConnection g f)
    (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hbot : f ⊥ = ⊥)
    (hfr : ∀ a b, g (a ⊓ f b) = g a ⊓ b) :
    (∀ b c, f (b ⊓ c) = f b ⊓ f c) ∧ (∀ b c, f (b ⇨ c) = f b ⇨ f c) ∧ (∀ b, f bᶜ = (f b)ᶜ) := by
  have himp := (open_iff_frobenius gc hinf).1 hfr
  exact ⟨hinf, himp, fun b => by rw [← himp_bot, himp, hbot, himp_bot]⟩

end Heyting

/-! ## Prop 2.3: left fibrations are fibrations in the fibres -/

/-- **Prop 2.3** (p. 38): let `L ⊣ ev` be the adjunction of a point (evaluation at `x` and its left
adjoint). If `L` sends the trivial cofibrations `J` of `M` into the trivial cofibrations `J'` of the
left (injective) structure, then every left fibration (`J'.rlp`) is a fibration of `M` at `x`
(`J.rlp`). -/
theorem prop_2_3 {M D : Type*} [Category M] [Category D] {L : M ⥤ D} {ev : D ⥤ M} (adj : L ⊣ ev)
    {J : MorphismProperty M} {J' : MorphismProperty D}
    (hL : ∀ ⦃A B⦄ (j : A ⟶ B), J j → J' (L.map j))
    {X Y : D} (φ : X ⟶ Y) (hφ : J'.rlp φ) : J.rlp (ev.map φ) := fun _ _ j hj =>
  (adj.hasLiftingProperty_iff j φ).1 (hφ _ (hL j hj))

/-- **Prop 2.3, dual** ("the elements of Cofib for the right structure are injective on objects in
the fibres"): along `ev ⊣ R` with `R` sending trivial fibrations to trivial fibrations, right
cofibrations are cofibrations in each fibre. -/
theorem prop_2_3_dual {M D : Type*} [Category M] [Category D] {ev : D ⥤ M} {R : M ⥤ D}
    (adj : ev ⊣ R) {J : MorphismProperty M} {J' : MorphismProperty D}
    (hR : ∀ ⦃A B⦄ (j : A ⟶ B), J j → J' (R.map j)) {X Y : D} (ψ : X ⟶ Y) (hψ : J'.llp ψ) :
    J.llp (ev.map ψ) := fun _ _ j hj =>
  (adj.hasLiftingProperty_iff ψ j).2 (hψ _ (hR j hj))

/-! ## Thm 2.3 (Σ part): geometric fibrations compose -/

/-- **Thm 2.3, Σ part** (p. 42, following Arndt–Kapulkin): Grothendieck fibrations are stable under
composition. So `Σ_f = f ∘ −`, the left adjoint of the pullback along a geometric fibration,
preserves geometric fibrations. The Π part (Giraud's bi-adjunction) is not formalized. -/
theorem isFibered_comp {𝒴 : Type*} [Category 𝒴] (p : 𝒳 ⥤ 𝒴) (q : 𝒴 ⥤ 𝒮) [p.IsFibered]
    [q.IsFibered] : (p ⋙ q).IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
  obtain ⟨b', ψ, hψ⟩ := IsPreFibered.exists_isCartesian q rfl f
  obtain ⟨c, φ, hφ⟩ := IsPreFibered.exists_isCartesian p rfl ψ
  obtain rfl : q.obj b' = R := IsHomLift.domain_eq q f ψ
  obtain rfl : p.obj c = b' := IsHomLift.domain_eq p ψ φ
  obtain rfl : ψ = p.map φ := IsHomLift.eq_of_isHomLift p ψ φ
  obtain rfl : f = q.map (p.map φ) := IsHomLift.eq_of_isHomLift q f (p.map φ)
  have : (p ⋙ q).IsHomLift (q.map (p.map φ)) φ :=
    inferInstanceAs ((p ⋙ q).IsHomLift ((p ⋙ q).map φ) φ)
  refine ⟨c, φ, ⟨fun {a'} g φ' hφ' => ?_⟩⟩
  have h1 : q.IsHomLift (g ≫ q.map (p.map φ)) (p.map φ') :=
    IsHomLift.of_fac' q _ _ rfl rfl (IsHomLift.fac' (p ⋙ q) (g ≫ q.map (p.map φ)) φ')
  let χ₁ := Functor.IsStronglyCartesian.map q (q.map (p.map φ)) (p.map φ)
    (f' := g ≫ q.map (p.map φ)) rfl (p.map φ')
  have hχ₁ : χ₁ ≫ p.map φ = p.map φ' := Functor.IsStronglyCartesian.fac q _ _ rfl _
  have h2 : p.IsHomLift (χ₁ ≫ p.map φ) φ' := IsHomLift.of_fac' p _ _ rfl rfl (by simp [hχ₁])
  let χ := Functor.IsStronglyCartesian.map p (p.map φ) φ (f' := χ₁ ≫ p.map φ) rfl φ'
  refine ⟨χ, ⟨?_, Functor.IsStronglyCartesian.fac p _ _ rfl _⟩, ?_⟩
  · have hχ : p.map χ = χ₁ := (IsHomLift.eq_of_isHomLift p χ₁ χ).symm
    have hg : q.map χ₁ = g := (IsHomLift.eq_of_isHomLift q g χ₁).symm
    exact IsHomLift.of_fac' (p ⋙ q) g χ rfl rfl (by simp [Functor.comp_map, hχ, hg])
  · rintro χ' ⟨hχ', hχ'φ⟩
    have h3 : q.IsHomLift g (p.map χ') :=
      IsHomLift.of_fac' q _ _ rfl rfl (IsHomLift.fac' (p ⋙ q) g χ')
    have h4 : p.map χ' = χ₁ := Functor.IsStronglyCartesian.map_uniq q _ _ rfl _ (p.map χ')
      (by rw [← Functor.map_comp, hχ'φ])
    have h5 : p.IsHomLift χ₁ χ' := IsHomLift.of_fac' p _ _ rfl rfl (by simp [h4])
    exact Functor.IsStronglyCartesian.map_uniq p _ _ rfl _ χ' hχ'φ

/-! ## Thm 2.3 (Π part): fibrations lift factorizations (Conduché–Giraud) -/

/-- **Thm 2.3, Π part, existence**: a Grothendieck fibration lifts factorizations. If
`p(φ) = f ≫ g`, then `φ = χ ≫ ψ` with `χ` over `f` and `ψ` over `g`, where `ψ` is a strongly
cartesian lift of `g`. This is the lifting condition of Giraud and Conduché that makes `p`
exponentiable in `Cat`, i.e. gives the dependent product `Π_p` (right adjoint of pullback). -/
theorem lift_factorization (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {a c : 𝒳} (φ : a ⟶ c) {R : 𝒮}
    (f : p.obj a ⟶ R) (g : R ⟶ p.obj c) (h : p.map φ = f ≫ g) :
    ∃ (b : 𝒳) (χ : a ⟶ b) (ψ : b ⟶ c), χ ≫ ψ = φ ∧ p.IsHomLift f χ ∧ p.IsHomLift g ψ ∧
      p.IsStronglyCartesian g ψ := by
  obtain ⟨b, ψ, hψ⟩ := IsPreFibered.exists_isCartesian p rfl g
  have : p.IsHomLift (f ≫ g) φ := IsHomLift.of_fac' p _ φ rfl rfl (by simp [h])
  exact ⟨b, Functor.IsStronglyCartesian.map p g ψ (f' := f ≫ g) rfl φ, ψ,
    Functor.IsStronglyCartesian.fac p _ _ rfl _, inferInstance, inferInstance, inferInstance⟩

/-- **Thm 2.3, Π part, connectedness**: any other lifted factorization `φ = χ' ≫ ψ'` maps to the
cartesian one by a unique vertical morphism `θ`, with `θ ≫ ψ = ψ'` and `χ' ≫ θ = χ`. So the category
of lifts of a factorization is connected: `p` is a Conduché functor. -/
theorem lift_factorization_connected (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {a b b' c : 𝒳} {R : 𝒮}
    (f : p.obj a ⟶ R) (g : R ⟶ p.obj c) (χ : a ⟶ b) (ψ : b ⟶ c) [p.IsStronglyCartesian g ψ]
    [p.IsHomLift f χ] (χ' : a ⟶ b') (ψ' : b' ⟶ c) [p.IsHomLift f χ'] [p.IsHomLift g ψ']
    (hφ : χ' ≫ ψ' = χ ≫ ψ) :
    ∃! θ : b' ⟶ b, p.IsHomLift (𝟙 R) θ ∧ θ ≫ ψ = ψ' ∧ χ' ≫ θ = χ := by
  have : p.IsHomLift (𝟙 R ≫ g) ψ' := by simpa using (inferInstance : p.IsHomLift g ψ')
  let θ := Functor.IsStronglyCartesian.map p g ψ (f' := 𝟙 R ≫ g) rfl ψ'
  have hθ : θ ≫ ψ = ψ' := Functor.IsStronglyCartesian.fac p _ _ rfl _
  have hfg : p.IsHomLift (f ≫ g) (χ' ≫ ψ') := inferInstance
  refine ⟨θ, ⟨inferInstance, hθ, ?_⟩, fun θ' hθ' => ?_⟩
  swap
  · have : p.IsHomLift (𝟙 R) θ' := hθ'.1
    exact Functor.IsStronglyCartesian.map_uniq p g ψ rfl ψ' θ' hθ'.2.1
  have h1 : p.IsHomLift (f ≫ g) (χ ≫ ψ) := by rw [← hφ]; exact hfg
  have e1 := Functor.IsStronglyCartesian.map_uniq p g ψ (f' := f ≫ g) rfl (χ ≫ ψ) (χ' ≫ θ)
    (by rw [Category.assoc, hθ, hφ])
  have e2 := Functor.IsStronglyCartesian.map_uniq p g ψ (f' := f ≫ g) rfl (χ ≫ ψ) χ rfl
  exact e1.trans e2.symm

end Fibrations
