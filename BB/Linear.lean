/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin, Appendix E: tensorial negation in a closed symmetric monoidal category

Let `𝒜` be a closed symmetric monoidal category (the "propositions" of a linear theory) and `P` an
object. Write `¬A = A ⊸ P` (`neg`).

* **Prop E.3** (`negFunctor`, `basic`, `tensorial`, `pole`): `A ↦ A ⊸ P` is a tensorial negation
  with pole `P`. That is, a contravariant functor with the natural bijections (63)
  `Hom(B, ¬A) ≃ Hom(A, ¬B)` and (64) `Hom(A ⊗ B, ¬C) ≃ Hom(A, ¬(B ⊗ C))`, and `¬1 ≅ P`. `negAdj`
  packages (63) as an adjunction. In the paper's notation (`¬ : 𝒜 → 𝒜ᵒᵖ`), it is `¬ ⊣ ¬ᵒᵖ`.
* The unit `η : A → ¬¬A` (65) is the image of `𝟙_{¬A}` under (63) (`η`).
* **Lemma E.1** (`strength`, `costrength`): the strength `¬¬A ⊗ B → ¬¬(A ⊗ B)`. It is built exactly
  as in the paper's proof: (64), then (63), then `¬`, then (64) again, starting from `η_{A⊗B}`.
* **Lemma E.2** (`lemma_E_2`): if `R → R ⊗ Q`, then `Q ⊸ ¬R → ¬R`. Conditioning by `Q` keeps
  "`T` excludes `R`".
* **Prop E.1** (`prop_E_1`, `exclusionAction`): for an exponential object `G = !Γ` (a comonoid),
  the propositions implied by `G` contain `1` and are closed under `⊗`. They act by conditioning on
  the theories excluding `G`.
* **Prop E.2** (`SetModel.prop_E_2`), in the model `Set` (`⊗ = ×`, `¬A = A → P`): `¬` is monoidal
  (the two double strengths (60), (61) of `¬¬` coincide) iff every `η_{¬A}` is a bijection; both
  hold iff `P` has at most one element (`negMonoidal_iff`). At `A = 1` the condition reads
  `P ≈ ((P ⇒ P) ⇒ P)`, which the paper calls non-trivial (p. 139); it fails for `P = 2`
  (`prop_E_2_set`). Hasegawa's theorem in a general closed symmetric monoidal category is not
  formalized.
* **Corollary after Prop E.2** (`cor_prop_E_2`): `¬` induces an equivalence between the full
  subcategory `𝒜_η` (objects where `η` is an isomorphism) and its opposite, in any closed symmetric
  monoidal category, without the commutativity hypothesis. The paper states it in the commutative
  case and cites [Bel08, Prop 1.31].
* **Erratum** (`erratum_E`): the paper says that a negation gives "a canonical bijection between
  `Hom(¬A, B)` and `Hom(¬B, A)`". For the negation of Prop E.3 this fails already in `Set`
  (`P = 2`, `A = ∅`, `B = 1`). The correct bijection is (63), `Hom(B, ¬A) ≃ Hom(A, ¬B)`. The paper's
  adjunction `¬ᵒᵖ ⊣ ¬` (p. 135) does not exist (`erratum_E_adj`); the one that exists is `¬ ⊣ ¬ᵒᵖ`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace Linear

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  (P : C)

/-- `¬A = A ⊸ P`. -/
abbrev neg (A : C) : C := (ihom A).obj P

/-- Prop E.3: `¬` is a contravariant functor `𝒜ᵒᵖ → 𝒜`. -/
def negFunctor : Cᵒᵖ ⥤ C := internalHom.flip.obj P

/-- `¬f : ¬B → ¬A` for `f : A → B`. -/
abbrev negMap {A B : C} (f : A ⟶ B) : neg P B ⟶ neg P A := (pre f).app P

/-- **(63)**: `Hom(B, A ⊸ P) ≃ Hom(B ⊗ A, P) ≃ Hom(A, B ⊸ P)`. -/
def basic (A B : C) : (B ⟶ neg P A) ≃ (A ⟶ neg P B) :=
  ((ihom.adjunction A).homEquiv B P).symm.trans
    (((β_ A B).homCongr (Iso.refl P)).trans ((ihom.adjunction B).homEquiv A P))

/-- **(64)**, the tensorial axiom: `Hom(A ⊗ B, C ⊸ P) ≃ Hom(A ⊗ B ⊗ C, P) ≃ Hom(A, (B ⊗ C) ⊸ P)`. -/
def tensorial (A B D : C) : (A ⊗ B ⟶ neg P D) ≃ (A ⟶ neg P (B ⊗ D)) :=
  ((ihom.adjunction D).homEquiv (A ⊗ B) P).symm.trans
    (((β_ D (A ⊗ B) ≪≫ α_ A B D ≪≫ β_ A (B ⊗ D)).homCongr (Iso.refl P)).trans
      ((ihom.adjunction (B ⊗ D)).homEquiv A P))

lemma uncurry_basic {A B : C} (g : B ⟶ neg P A) :
    uncurry (basic P A B g) = (β_ A B).inv ≫ uncurry g := by
  simp only [basic, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    homEquiv_symm_apply_eq]
  exact uncurry_curry _

/-- (63) is natural: `basic (f ≫ g) = basic g ≫ ¬f`. -/
lemma basic_natural {A B B' : C} (f : B ⟶ B') (g : B' ⟶ neg P A) :
    basic P A B (f ≫ g) = basic P A B' g ≫ negMap P f :=
  uncurry_injective (by
    rw [uncurry_pre_app, uncurry_basic, uncurry_basic, uncurry_natural_left,
      BraidedCategory.braiding_inv_naturality_left_assoc])

/-- (63) is its own inverse (by the symmetry `β² = 1`). -/
lemma basic_basic {A B : C} (g : B ⟶ neg P A) : basic P B A (basic P A B g) = g :=
  uncurry_injective (by
    rw [uncurry_basic, uncurry_basic, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
      ← SymmetricCategory.braiding_swap_eq_inv_braiding, SymmetricCategory.symmetry_assoc])

/-- **Prop E.3**, (63) as an adjunction, natural in both variables. Here `negFunctor P : 𝒜ᵒᵖ ⥤ 𝒜`
and `(negFunctor P).rightOp : 𝒜 ⥤ 𝒜ᵒᵖ`; in the paper's notation this is `¬ ⊣ ¬ᵒᵖ`. -/
def negAdj : (negFunctor P).rightOp ⊣ negFunctor P :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B A =>
        { toFun := fun f => basic P B (unop A) f.unop
          invFun := fun g => (basic P (unop A) B g).op
          left_inv := fun f => Quiver.Hom.unop_inj (basic_basic P f.unop)
          right_inv := fun g => basic_basic P g }
      homEquiv_naturality_left_symm := fun f g => Quiver.Hom.unop_inj (basic_natural P f g)
      homEquiv_naturality_right := fun f g => basic_natural P g.unop f.unop }

/-- Prop E.3: the pole `¬1` is `P`. -/
def pole : neg P (𝟙_ C) ≅ P := (unitNatIso.app P).symm

/-- (65): the unit `η_A : A → ¬¬A`, the image of `𝟙_{¬A}` under (63). -/
def η (A : C) : A ⟶ neg P (neg P A) := basic P A (neg P A) (𝟙 _)

/-- **Lemma E.1**: the strength `¬¬A ⊗ B → ¬¬(A ⊗ B)`, following the paper's proof (56)–(58). -/
def strength (A B : C) : neg P (neg P A) ⊗ B ⟶ neg P (neg P (A ⊗ B)) :=
  (tensorial P _ B _).symm
    (negMap P (basic P (B ⊗ neg P (A ⊗ B)) A (tensorial P A B _ (η P (A ⊗ B)))))

/-- **Lemma E.1**: the costrength `A ⊗ ¬¬B → ¬¬(A ⊗ B)`. -/
def costrength (A B : C) : A ⊗ neg P (neg P B) ⟶ neg P (neg P (A ⊗ B)) :=
  (β_ A _).hom ≫ strength P B A ≫ negMap P (negMap P (β_ B A).hom)

/-- **Lemma E.2**: from `R → R ⊗ Q`, a morphism `Q ⊸ ¬R → ¬R`. So conditioning by `Q` sends a theory
that excludes `R` (contains a proposition above `¬R`) to one that still excludes `R`. -/
def lemma_E_2 {R Q : C} (m : R ⟶ R ⊗ Q) : (ihom Q).obj (neg P R) ⟶ neg P R :=
  curry (m ▷ _ ≫ (α_ R Q _).hom ≫ R ◁ (ihom.ev Q).app (neg P R) ≫ (ihom.ev R).app P)

/-! ## Linear exponentials (Prop E.1) -/

section Exponential

open ComonObj

variable {G : C} [ComonObj G]

omit [SymmetricCategory C] [MonoidalClosed C] in
/-- **Prop E.1**: for an exponential object `G = !Γ`, a commutative comonoid with diagonal `d` and
counit `e`, the propositions implied by `G` contain `1` and are closed under `⊗`. The product is
`d ≫ (f ⊗ g)`. -/
theorem prop_E_1 : Nonempty (G ⟶ 𝟙_ C) ∧
    ∀ {Q Q' : C}, Nonempty (G ⟶ Q) → Nonempty (G ⟶ Q') → Nonempty (G ⟶ Q ⊗ Q') :=
  ⟨⟨ε⟩, fun ⟨f⟩ ⟨g⟩ => ⟨Δ ≫ (f ⊗ₘ g)⟩⟩

/-- App. E, end: if `G = !Γ` implies `Q`, then `G → G ⊗ G → G ⊗ Q`. So by Lemma E.2, conditioning by
`Q` sends theories excluding `G` to theories excluding `G`. -/
def exclusionAction {Q : C} (f : G ⟶ Q) : (ihom Q).obj (neg P G) ⟶ neg P G :=
  lemma_E_2 P (Δ ≫ G ◁ f)

end Exponential

/-! ## Corollary after Prop E.2: `¬` is an equivalence between `𝒜_η` and its opposite

The paper (p. 138, citing [Bel08, Prop 1.31]) states it in the commutative case; it holds in
general. `𝒜_η` is the full subcategory of the objects on which `η` is an isomorphism. -/

section Fixed

/-- The unit of `negAdj` is `η`. -/
lemma negAdj_unit_app (A : C) : (negAdj P).unit.app A = η P A := rfl

/-- The counit of `negAdj` at `op B` is `η_B`, seen in `𝒜ᵒᵖ`. -/
lemma negAdj_counit_app (B : Cᵒᵖ) : (negAdj P).counit.app B = (η P (unop B)).op := rfl

omit [SymmetricCategory C] in
/-- `¬f` is `negFunctor` applied to `f.op`. -/
lemma negMap_eq {A B : C} (f : A ⟶ B) : negMap P f = (negFunctor P).map f.op := rfl

/-- The triangle identity `η_{¬B} ≫ ¬η_B = 𝟙`. -/
lemma η_neg_comp (B : C) : η P (neg P B) ≫ negMap P (η P B) = 𝟙 _ :=
  (negAdj P).right_triangle_components (op B)

/-- `𝒜_η`: the objects on which `η` is an isomorphism. -/
def etaIso : ObjectProperty C := fun A => IsIso (η P A)

/-- `¬` preserves `𝒜_η`: if `η_A` is iso, so is `η_{¬A}` (its inverse is `¬η_A`). -/
lemma etaIso_neg {A : C} (h : etaIso P A) : etaIso P (neg P A) := by
  have : IsIso (η P A) := h
  have : IsIso (negMap P (η P A)) := ((negFunctor P).mapIso (asIso (η P A)).op).isIso_hom
  have : IsIso (η P (neg P A) ≫ negMap P (η P A)) := by rw [η_neg_comp]; infer_instance
  exact IsIso.of_isIso_comp_right (η P (neg P A)) (negMap P (η P A))

/-- `¬` restricted to `𝒜_η`, as a contravariant functor `𝒜_ηᵒᵖ ⥤ 𝒜_η`. -/
def negEta : (etaIso P).FullSubcategoryᵒᵖ ⥤ (etaIso P).FullSubcategory :=
  (etaIso P).lift ((etaIso P).ι.op ⋙ negFunctor P) (fun X => etaIso_neg P (unop X).property)

/-- The restriction commutes with the inclusions, on the nose. -/
def negEtaComm₁ : (etaIso P).ι ⋙ (negFunctor P).rightOp ≅ (negEta P).rightOp ⋙ (etaIso P).ι.op :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

/-- … and on the other side. -/
def negEtaComm₂ : (etaIso P).ι.op ⋙ negFunctor P ≅ negEta P ⋙ (etaIso P).ι :=
  ((etaIso P).liftCompιIso _ _).symm

/-- `negAdj` restricted to `𝒜_η`. -/
noncomputable abbrev negAdjEta : (negEta P).rightOp ⊣ negEta P :=
  (negAdj P).restrictFullyFaithful (etaIso P).fullyFaithfulι (etaIso P).fullyFaithfulι.op
    (negEtaComm₁ P) (negEtaComm₂ P)

instance (X : (etaIso P).FullSubcategory) : IsIso ((negAdjEta P).unit.app X) := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app (negAdj P) (etaIso P).fullyFaithfulι
    (etaIso P).fullyFaithfulι.op (negEtaComm₁ P) (negEtaComm₂ P) X
  have h1 : IsIso ((negAdj P).unit.app ((etaIso P).ι.obj X)) := X.property
  have : IsIso ((etaIso P).ι.map ((negAdjEta P).unit.app X)) := by
    rw [h]; exact IsIso.comp_isIso
  exact (etaIso P).fullyFaithfulι.isIso_of_isIso_map _

instance (Y : (etaIso P).FullSubcategoryᵒᵖ) : IsIso ((negAdjEta P).counit.app Y) := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (negAdj P) (etaIso P).fullyFaithfulι
    (etaIso P).fullyFaithfulι.op (negEtaComm₁ P) (negEtaComm₂ P) Y
  have h1 : IsIso ((negAdj P).counit.app ((etaIso P).ι.op.obj Y)) :=
    (isIso_op_iff _).2 (unop Y).property
  have : IsIso ((etaIso P).ι.op.map ((negAdjEta P).counit.app Y)) := by
    rw [h]; exact IsIso.comp_isIso
  exact (etaIso P).fullyFaithfulι.op.isIso_of_isIso_map _

/-- **Corollary after Prop E.2** (p. 138): `¬` induces an equivalence between the full
subcategory `𝒜_η` and its opposite. No commutativity is needed. -/
noncomputable def cor_prop_E_2 : (etaIso P).FullSubcategory ≌ (etaIso P).FullSubcategoryᵒᵖ :=
  (negAdjEta P).toEquivalence

end Fixed

end Linear

/-! ## Prop E.2 in the model `Set` (`⊗ = ×`, `¬A = A → P`)

The double negation `¬¬A = (A → P) → P` is the continuation monad. Its two double strengths
`¬¬A × ¬¬B → ¬¬(A × B)` run the two continuations in the two orders. "`¬` is monoidal" (the monad is
commutative, Kock) means that they coincide. Hasegawa's criterion holds in this model: both
conditions are equivalent to `P` having at most one element. -/

namespace Linear.SetModel

universe u

/-- The first double strength: run `m`, then `n`. -/
def dst₁ {P A B : Type u} (m : (A → P) → P) (n : (B → P) → P) : (A × B → P) → P :=
  fun k => m fun a => n fun b => k (a, b)

/-- The second double strength: run `n`, then `m`. -/
def dst₂ {P A B : Type u} (m : (A → P) → P) (n : (B → P) → P) : (A × B → P) → P :=
  fun k => n fun b => m fun a => k (a, b)

/-- `¬` is monoidal: the monad `¬¬` is commutative. -/
def NegMonoidal (P : Type u) : Prop :=
  ∀ (A B : Type u) (m : (A → P) → P) (n : (B → P) → P), dst₁ m n = dst₂ m n

/-- `η_{¬A} : ¬A → ¬¬¬A`. -/
def ηneg (P A : Type u) : (A → P) → ((A → P) → P) → P := fun f k => k f

theorem negMonoidal_iff (P : Type u) : NegMonoidal P ↔ Subsingleton P := by
  refine ⟨fun h => ⟨fun p q => ?_⟩, fun h A B m n => funext fun _ => Subsingleton.elim _ _⟩
  have := congrFun (h PUnit PUnit (fun _ => p) (fun _ => q)) (fun _ => p)
  simpa [dst₁, dst₂] using this

theorem ηneg_bijective_iff (P : Type u) :
    (∀ A : Type u, Function.Bijective (ηneg P A)) ↔ Subsingleton P := by
  refine ⟨fun h => ⟨fun p q => ?_⟩, fun _ A => ⟨fun _ _ _ => Subsingleton.elim _ _, fun F =>
    ⟨fun a => F fun k => k a, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨f, hf⟩ := (h PUnit).2 (fun _ => p)
  exact (congrFun hf (fun _ => q)).symm

/-- **Prop E.2 in `Set`** (Hasegawa's criterion): `¬ = (− → P)` is monoidal iff every
`η_{¬A} : ¬A → ¬¬¬A` is a bijection. Both hold exactly when `P` has at most one element. -/
theorem prop_E_2 (P : Type u) : NegMonoidal P ↔ ∀ A : Type u, Function.Bijective (ηneg P A) := by
  rw [negMonoidal_iff, ηneg_bijective_iff]

end Linear.SetModel

/-- **Prop E.2** (Hasegawa's criterion: `¬` is monoidal iff every `η_{¬A}` is an isomorphism). The
criterion fails for `¬ = (− ⊸ 2)` on `Set`, already at `A = 1`, where it reads
`P ≈ ((P ⇒ P) ⇒ P)` (non-trivial, the paper notes on p. 139). `η_{¬1}` is not surjective. -/
theorem Linear.prop_E_2_set :
    ¬ IsIso (Linear.η (C := Type) Bool (Linear.neg Bool (𝟙_ Type))) := fun h => by
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).1 h).2 (TypeCat.ofHom fun _ => true)
  have := congrArg (fun F => F.hom (TypeCat.ofHom fun _ => false)) hx
  exact Bool.false_ne_true this

/-- **Erratum (App. E, p. 135), as stated**: the paper takes `¬ : 𝒜 → 𝒜ᵒᵖ` and says its opposite
`¬ᵒᵖ : 𝒜ᵒᵖ → 𝒜` is *left* adjoint to `¬`. In Lean, `negFunctor P : 𝒜ᵒᵖ ⥤ 𝒜` is the paper's `¬ᵒᵖ` and
`(negFunctor P).rightOp` is the paper's `¬`. For `¬ = (− ⊸ 2)` on `Set`, the adjunction
`¬ᵒᵖ ⊣ ¬` does not exist. The adjunction that does exist is `negAdj : ¬ ⊣ ¬ᵒᵖ`, which is (63). -/
theorem Linear.erratum_E_adj :
    IsEmpty (Linear.negFunctor (C := Type) Bool ⊣ (Linear.negFunctor (C := Type) Bool).rightOp) :=
  ⟨fun adj => by
    let g := adj.homEquiv (Opposite.op PEmpty) PUnit (TypeCat.ofHom fun _ => PUnit.unit)
    exact (g.unop.hom (TypeCat.ofHom fun _ => true : (PUnit : Type) ⟶ Bool)).elim⟩

/-- **Erratum (App. E)**: with `¬A = (A → 2)` in `Set` (Prop E.3 for `P = 2`), `Hom(¬A, B)` and
`Hom(¬B, A)` are not in bijection: for `A = ∅` and `B = 1`, the first set has one element and the
second is empty. -/
theorem Linear.erratum_E :
    ¬ ∀ (A B : Type), Nonempty (((A → Bool) → B) ≃ ((B → Bool) → A)) := fun h => by
  obtain ⟨e⟩ := h Empty Unit
  exact ((e fun _ => ()) fun _ => true).elim
