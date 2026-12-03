/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin, Appendix A: Ω-sets (sets with fuzzy identities)

`Ω` is a complete Heyting algebra (a frame). An Ω-set is a set `X` with a symmetric, transitive
`δ : X × X → Ω` (18). A morphism is a relation `f : X × X' → Ω` satisfying (19)–(22). Composition is
`(f' ∘ f)(x, x'') = ⨆_{x'} f(x, x') ∧ f'(x', x'')` (23), and the identity is `δ` (24).

* `instance : Category (OSet Ω)`: **the category `Set_Ω`**. Formula (23) is well defined,
  associative and unital, by frame distributivity.
* `ΩU U`: the Ω-set of opens below `U`, with `δ = ∧`. `ι`: the restriction morphisms
  `f(ω_V, ω_W) = ω_V ∧ ω_W` (p. 122).
* `presheaf A`: `X_Ω(U) = Hom_{Set_Ω}(Ω_U, X)` (26), a presheaf on `Ω`.
* **Prop A.1** (`propA1`): a morphism of Ω-sets `f : X → Y` gives, by composition, a natural
  transformation `f_Ω : X_Ω → Y_Ω`.

**Toward Prop A.2** (`Set_Ω ≃ Sh(Ω)`, Fourman–Scott):
* `secEquiv`: `X_Ω(U)` is the set of "open coverings" (28) `s : X → Ω` with `⨆ s = U`.
* **`presheaf_isSheaf`**: `X_Ω` is a sheaf for the canonical topology (covers by joins). So
  `X ↦ X_Ω` lands in `Sh(Ω)`; this is the first half of the equivalence.
* The rest of Prop A.2 is in `BB/FourmanScott.lean`: the Ω-set of the local sections of a sheaf
  (the way back), the counit, and the equivalence (`propA2`).
-/

open CategoryTheory

namespace OmegaSet

variable {Ω : Type} [Order.Frame Ω]

/-- (18) An Ω-set. -/
structure OSet (Ω : Type) [Order.Frame Ω] where
  /-- The underlying set. -/
  X : Type
  /-- The `Ω`-valued equality. -/
  δ : X → X → Ω
  symm : ∀ x y, δ x y = δ y x
  trans : ∀ x y z, δ x y ⊓ δ y z ≤ δ x z

/-- (19)–(22) A morphism of Ω-sets. -/
@[ext] structure Hom (A B : OSet Ω) where
  /-- The `Ω`-valued relation. -/
  f : A.X → B.X → Ω
  h19 : ∀ x y x', A.δ x y ⊓ f x x' ≤ f y x'
  h20 : ∀ x x' y', f x x' ⊓ B.δ x' y' ≤ f x y'
  h21 : ∀ x x' y', f x x' ⊓ f x y' ≤ B.δ x' y'
  h22 : ∀ x, A.δ x x = ⨆ x', f x x'

variable {A B C D : OSet Ω}

lemma Hom.le_left (g : Hom A B) (x y) : g.f x y ≤ A.δ x x := (g.h22 x).symm ▸ le_iSup (g.f x) y
lemma Hom.le_right (g : Hom A B) (x y) : g.f x y ≤ B.δ y y := by
  simpa using g.h21 x y y

lemma OSet.le_diag (A : OSet Ω) (x y) : A.δ x y ≤ A.δ x x := by
  simpa [A.symm y x] using A.trans x y x

/-- (24) The identity morphism is `δ`. -/
def Hom.id (A : OSet Ω) : Hom A A where
  f := A.δ
  h19 x y x' := by rw [A.symm x y]; exact A.trans _ _ _
  h20 x x' y' := A.trans _ _ _
  h21 x x' y' := by rw [A.symm x x']; exact A.trans _ _ _
  h22 x := le_antisymm (le_iSup (A.δ x) x) (iSup_le fun y => A.le_diag x y)

/-- (23) Composition: `(f ∘ g)(x, z) = ⨆_y g(x, y) ∧ f(y, z)`. -/
def Hom.comp (g : Hom A B) (f : Hom B C) : Hom A C where
  f x z := ⨆ y, g.f x y ⊓ f.f y z
  h19 x y z := by
    rw [inf_iSup_eq]
    exact iSup_mono fun b => by rw [← inf_assoc]; exact inf_le_inf_right _ (g.h19 _ _ _)
  h20 x z z' := by
    rw [iSup_inf_eq]
    exact iSup_mono fun b => by rw [inf_assoc]; exact inf_le_inf_left _ (f.h20 _ _ _)
  h21 x z z' := by
    rw [iSup_inf_iSup]
    refine iSup_le fun ⟨b, c⟩ => ?_
    have h1 : g.f x b ⊓ f.f b z ⊓ (g.f x c ⊓ f.f c z') ≤ f.f c z :=
      le_trans (le_inf (le_trans (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)) (g.h21 x b c)) (inf_le_left.trans inf_le_right))
        (f.h19 b c z)
    exact (le_inf h1 (inf_le_right.trans inf_le_right)).trans (f.h21 c z z')
  h22 x := by
    rw [g.h22 x, iSup_comm]
    refine le_antisymm (iSup_mono fun b => ?_) (iSup_mono fun b => ?_)
    · rw [← inf_iSup_eq, ← f.h22 b]; exact le_inf le_rfl (g.le_right x b)
    · rw [← inf_iSup_eq]; exact inf_le_left

lemma Hom.comp_id (g : Hom A B) :
    g.comp (Hom.id B) = g := Hom.ext <| funext fun x => funext fun y =>
  le_antisymm (iSup_le fun b => g.h20 x b y)
    (le_iSup_of_le y (le_inf le_rfl (g.le_right x y)))

lemma Hom.id_comp (g : Hom A B) :
    (Hom.id A).comp g = g := Hom.ext <| funext fun x => funext fun y =>
  le_antisymm (iSup_le fun a => by rw [show (Hom.id A).f = A.δ from rfl, A.symm]; exact g.h19 a x y)
    (le_iSup_of_le x (le_inf (g.le_left x y) le_rfl))

lemma Hom.assoc (g : Hom A B) (f : Hom B C) (h : Hom C D) :
    (g.comp f).comp h = g.comp (f.comp h) := Hom.ext <| funext fun x => funext fun d => by
  simp only [Hom.comp, iSup_inf_eq, inf_iSup_eq, inf_assoc]
  exact iSup_comm

/-- **The category `Set_Ω` of Ω-sets.** -/
instance : Category (OSet Ω) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

@[simp] lemma comp_f (g : A ⟶ B) (f : B ⟶ C) (x z) :
    (g ≫ f).f x z = ⨆ y, g.f x y ⊓ f.f y z := rfl

/-- The Ω-set `Ω_U` of opens below `U`, with fuzzy equality `ω ∧ ω'` (domain of `ω` is `ω`). -/
def ΩU (U : Ω) : OSet Ω where
  X := {ω : Ω // ω ≤ U}
  δ a b := a.1 ⊓ b.1
  symm _ _ := inf_comm _ _
  trans _ _ _ := le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)

/-- Restriction `Ω_V → Ω_W` for `V ≤ W`: `f(ω_V, ω_W) = ω_V ∧ ω_W` (p. 122). -/
def ι {V W : Ω} (hVW : V ≤ W) : ΩU V ⟶ ΩU W where
  f a b := a.1 ⊓ b.1
  h19 _ _ _ := le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  h20 _ _ _ := le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  h21 _ _ _ := le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  h22 a := le_antisymm (le_iSup_of_le ⟨a.1, a.2.trans hVW⟩ le_rfl)
      (iSup_le fun _ => le_inf inf_le_left inf_le_left)

lemma ι_refl (U : Ω) : ι (le_refl U) = 𝟙 (ΩU U) := Hom.ext rfl

lemma ι_comp {U V W : Ω} (h₁ : U ≤ V) (h₂ : V ≤ W) : ι h₁ ≫ ι h₂ = ι (h₁.trans h₂) :=
  Hom.ext <| funext fun a => funext fun c => le_antisymm
    (iSup_le fun _ => le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
    (le_iSup_of_le ⟨a.1, a.2.trans h₁⟩
      (show a.1 ⊓ c.1 ≤ (a.1 ⊓ a.1) ⊓ (a.1 ⊓ c.1) from le_inf
          (le_inf inf_le_left inf_le_left) le_rfl))

/-- (26) The presheaf `X_Ω(U) = Hom_{Set_Ω}(Ω_U, X)` on `Ω`, with restriction by precomposition. -/
def presheaf (A : OSet Ω) : Ωᵒᵖ ⥤ Type where
  obj U := ΩU U.unop ⟶ A
  map h := TypeCat.ofHom fun g => ι (leOfHom h.unop) ≫ g
  map_id U := by
    ext g; change ι _ ≫ g = g
    exact (congrArg (· ≫ g) (ι_refl _)).trans (Category.id_comp g)
  map_comp f h := by
    ext g; change ι _ ≫ g = ι _ ≫ (ι _ ≫ g)
    rw [← Category.assoc, ι_comp]

/-- **Prop A.1**: a morphism of Ω-sets `f : X → Y` gives, by composition, a natural transformation
of presheaves `f_Ω : X_Ω → Y_Ω`. -/
def propA1 (f : A ⟶ B) : presheaf A ⟶ presheaf B where
  app U := TypeCat.ofHom fun g => g ≫ f
  naturality _ _ h := by
    ext g; exact Category.assoc _ _ _

/-! ## Toward Prop A.2: `X_Ω` is a sheaf for the canonical topology (covers by joins)

A section of `X_Ω` over `U` is determined by its value on `U` itself (by (19)). It is a function
`s : X → Ω` with `s(x) ∧ δ(x, y) ≤ s(y)`, `s(x) ∧ s(y) ≤ δ(x, y)` and `⨆ s = U`: the "open coverings
of `U`" of (28). Compatible families on a cover `U = ⨆ Vᵢ` glue, uniquely, by pointwise joins. -/

/-- Sections over `U` in the form (28). -/
@[ext] structure Sec (A : OSet Ω) (U : Ω) where
  /-- The value at each element. -/
  s : A.X → Ω
  h20 : ∀ x y, s x ⊓ A.δ x y ≤ s y
  h21 : ∀ x y, s x ⊓ s y ≤ A.δ x y
  sup : ⨆ x, s x = U

lemma Sec.le {U : Ω} (σ : Sec A U) (x) : σ.s x ≤ U := (le_iSup σ.s x).trans σ.sup.le

/-- The top element `U` of `Ω_U`. -/
def top (U : Ω) : (ΩU U).X := ⟨U, le_rfl⟩

lemma Hom.le_dom {U : Ω} (g : ΩU U ⟶ A) (ω : (ΩU U).X) (x : A.X) : g.f ω x ≤ ω.1 :=
  (g.le_left ω x).trans inf_le_left

/-- A morphism `Ω_U → X` is determined by its value at `U`: `g(ω, x) = ω ∧ g(U, x)`. -/
lemma Hom.eq_inf_top {U : Ω} (g : ΩU U ⟶ A) (ω : (ΩU U).X) (x : A.X) :
    g.f ω x = ω.1 ⊓ g.f (top U) x := by
  apply le_antisymm
  · refine le_inf (g.le_dom ω x) ?_
    have h := g.h19 ω (top U) x
    exact le_trans (le_inf (show g.f ω x ≤ ω.1 ⊓ U from le_inf (g.le_dom ω x)
      ((g.le_dom ω x).trans ω.2)) le_rfl) h
  · have h := g.h19 (top U) ω x
    exact le_trans (le_inf (show ω.1 ⊓ g.f (top U) x ≤ U ⊓ ω.1 from
      le_inf (inf_le_left.trans ω.2) inf_le_left) inf_le_right) h

/-- `X_Ω(U) ≃` sections of the form (28). -/
def secEquiv (U : Ω) : (ΩU U ⟶ A) ≃ Sec A U where
  toFun g := ⟨fun x => g.f (top U) x, fun x y => g.h20 _ x y, fun x y => g.h21 _ x y,
    by rw [← g.h22 (top U)]; exact inf_idem U⟩
  invFun σ :=
    { f := fun ω x => ω.1 ⊓ σ.s x
      h19 := fun _ _ _ => le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
      h20 := fun _ x y => le_inf (inf_le_left.trans inf_le_left)
        ((inf_le_inf_right _ inf_le_right).trans (σ.h20 x y))
      h21 := fun _ x y => (inf_le_inf inf_le_right inf_le_right).trans (σ.h21 x y)
      h22 := fun ω => by
        change ω.1 ⊓ ω.1 = _
        rw [← inf_iSup_eq, σ.sup, inf_idem, inf_eq_left.2 ω.2] }
  left_inv g := Hom.ext <| funext fun ω => funext fun x => (Hom.eq_inf_top g ω x).symm
  right_inv σ := Sec.ext <| funext fun x => inf_eq_right.2 (σ.le x)

/-- Restriction of sections along `V ≤ U`: `s ↦ V ∧ s`. -/
def Sec.res {U V : Ω} (h : V ≤ U) (σ : Sec A U) : Sec A V where
  s x := V ⊓ σ.s x
  h20 x y := by rw [inf_assoc]; exact inf_le_inf_left _ (σ.h20 x y)
  h21 x y := (inf_le_inf inf_le_right inf_le_right).trans (σ.h21 x y)
  sup := by rw [← inf_iSup_eq, σ.sup, inf_eq_left.2 h]

/-- The restriction of `X_Ω` (precomposition with `ι`) is `Sec.res` under `secEquiv`. -/
lemma secEquiv_res {U V : Ω} (h : V ≤ U) (g : ΩU U ⟶ A) :
    secEquiv V (ι h ≫ g) = (secEquiv U g).res h := by
  refine Sec.ext <| funext fun x => ?_
  change (⨆ ω : (ΩU U).X, (V ⊓ ω.1) ⊓ g.f ω x) = V ⊓ g.f (top U) x
  refine le_antisymm (iSup_le fun ω => ?_) (le_iSup_of_le (top U) ?_)
  · rw [Hom.eq_inf_top g ω x]
    exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · change V ⊓ _ ≤ (V ⊓ U) ⊓ _
    rw [inf_eq_left.2 h]

/-- **`X_Ω` is a sheaf** (step toward Prop A.2, and the sheaf claim in the proof of Prop A.1):
compatible sections on a cover `U = ⨆ Vᵢ` glue uniquely. -/
theorem sec_glue {ι' : Type*} {U : Ω} (V : ι' → Ω) (hU : ⨆ i, V i = U) (σ : ∀ i, Sec A (V i))
    (compat : ∀ i j x, V j ⊓ (σ i).s x = V i ⊓ (σ j).s x) :
    ∃! τ : Sec A U, ∀ i, τ.res ((le_iSup V i).trans hU.le) = σ i := by
  have hle : ∀ i x, (σ i).s x ≤ V i := fun i x => (σ i).le x
  let τ : Sec A U :=
    { s := fun x => ⨆ i, (σ i).s x
      h20 := fun x y => by rw [iSup_inf_eq]; exact iSup_mono fun i => (σ i).h20 x y
      h21 := fun x y => by
        rw [iSup_inf_iSup]
        refine iSup_le fun ⟨i, j⟩ => ?_
        have h1 : (σ i).s x ⊓ (σ j).s y ≤ (σ i).s x ⊓ (σ i).s y :=
          le_inf inf_le_left (le_trans (le_inf (inf_le_left.trans (hle i x)) inf_le_right)
            ((compat j i y).le.trans inf_le_right))
        exact h1.trans ((σ i).h21 x y)
      sup := by rw [iSup_comm]; exact (iSup_congr fun i => (σ i).sup).trans hU }
  refine ⟨τ, fun i => Sec.ext <| funext fun x => ?_, fun τ' hτ' => Sec.ext <| funext fun x => ?_⟩
  · change V i ⊓ ⨆ j, (σ j).s x = (σ i).s x
    rw [inf_iSup_eq]
    exact le_antisymm (iSup_le fun j => (compat j i x).le.trans inf_le_right)
      (le_iSup_of_le i (le_inf (hle i x) le_rfl))
  · change τ'.s x = ⨆ i, (σ i).s x
    have hx : τ'.s x = ⨆ i, V i ⊓ τ'.s x := by
      rw [← iSup_inf_eq, hU, inf_eq_right.2 (τ'.le x)]
    rw [hx]
    exact iSup_congr fun i => congrArg (fun σ' : Sec A (V i) => σ'.s x) (hτ' i)

/-- **`X_Ω` (26) is a sheaf for the canonical topology of `Ω`**: a family `gᵢ ∈ X_Ω(Vᵢ)` that agrees
on the overlaps `Vᵢ ∧ Vⱼ` glues to a unique `g ∈ X_Ω(⨆ Vᵢ)`. This is the first half of the
equivalence `Set_Ω ≃ Sh(Ω)` (Prop A.2), and the sheaf claim inside the paper's proof of Prop A.1. -/
theorem presheaf_isSheaf {ι' : Type*} {U : Ω} (V : ι' → Ω) (hU : ⨆ i, V i = U)
    (g : ∀ i, ΩU (V i) ⟶ A)
    (compat : ∀ i j, ι (inf_le_left : V i ⊓ V j ≤ V i) ≫ g i = ι inf_le_right ≫ g j) :
    ∃! h : ΩU U ⟶ A, ∀ i, ι ((le_iSup V i).trans hU.le) ≫ h = g i := by
  let σ := fun i => secEquiv (V i) (g i)
  have hc : ∀ i j x, V j ⊓ (σ i).s x = V i ⊓ (σ j).s x := fun i j x => by
    have hres : (σ i).res (inf_le_left : V i ⊓ V j ≤ V i) = (σ j).res inf_le_right := by
      simp only [σ]; rw [← secEquiv_res, ← secEquiv_res, compat i j]
    have := congrArg (fun t : Sec A (V i ⊓ V j) => t.s x) hres
    simp only [Sec.res] at this
    calc V j ⊓ (σ i).s x = (V i ⊓ V j) ⊓ (σ i).s x := by
          rw [inf_comm (V i), inf_assoc, inf_eq_right.2 ((σ i).le x)]
      _ = (V i ⊓ V j) ⊓ (σ j).s x := this
      _ = V i ⊓ (σ j).s x := by rw [inf_assoc, inf_eq_right.2 ((σ j).le x)]
  obtain ⟨τ, hτ, huniq⟩ := sec_glue V hU σ hc
  refine ⟨(secEquiv U).symm τ, fun i => (secEquiv (V i)).injective ?_, fun h' hh' => ?_⟩
  · rw [secEquiv_res, Equiv.apply_symm_apply]; exact hτ i
  · refine (secEquiv U).injective ?_
    rw [Equiv.apply_symm_apply]
    exact huniq _ fun i => by rw [← secEquiv_res, hh' i]

end OmegaSet
