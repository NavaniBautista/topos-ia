/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.OmegaSet

/-!
# Belfiore–Bennequin, Prop A.2 (Fourman–Scott): `Set_Ω ≃ Sh(Ω)`

`Ω` is a frame. A sheaf on `Ω` (for the canonical topology: covers by joins) is a presheaf whose
compatible families on every cover `U = ⨆ Vᵢ` glue uniquely (`Shf`).

* `Fs : OSet Ω ⥤ Shf Ω`, `A ↦ (U ↦ Sec A U)`: the functor `X ↦ X_Ω` of (26), via `secEquiv`.
* `Fs` is faithful (`Fs_faithful`), full (`Fs_full`) and essentially surjective (`Fs_essSurj`):
  **Prop A.2** (`propA2 : Fs.IsEquivalence`).
-/

open CategoryTheory

namespace OmegaSet

variable {Ω : Type} [Order.Frame Ω]

/-- Sheaves of sets on the frame `Ω` (canonical topology: covers by joins). -/
structure Shf (Ω : Type) [Order.Frame Ω] where
  /-- The sections over each element of the frame. -/
  obj : Ω → Type
  /-- Restriction to a smaller element. -/
  res : ∀ {U V : Ω}, V ≤ U → obj U → obj V
  res_id : ∀ {U} (s : obj U), res le_rfl s = s
  res_comp : ∀ {U V W : Ω} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : obj U),
      res h₂ (res h₁ s) = res (h₂.trans h₁) s
  glue : ∀ {ι : Type} {U : Ω} (V : ι → Ω) (hU : ⨆ i, V i = U) (s : ∀ i, obj (V i)),
    (∀ i j, res (inf_le_left : V i ⊓ V j ≤ V i) (s i) = res inf_le_right (s j)) →
    ∃! t : obj U, ∀ i, res ((le_iSup V i).trans hU.le) t = s i

/-- Morphisms of sheaves: natural families. -/
@[ext] structure Shf.Hom (S T : Shf Ω) where
  /-- The component over each element of the frame. -/
  app : ∀ U, S.obj U → T.obj U
  nat : ∀ {U V} (h : V ≤ U) (s : S.obj U), app V (S.res h s) = T.res h (app U s)

instance : Category (Shf Ω) where
  Hom := Shf.Hom
  id S := ⟨fun _ s => s, fun _ _ => rfl⟩
  comp f g := ⟨fun U s => g.app U (f.app U s), fun h s => by rw [f.nat, g.nat]⟩

@[ext] lemma Shf.hom_ext {S T : Shf Ω} {f g : S ⟶ T} (h : ∀ U s, f.app U s = g.app U s) : f = g :=
  Shf.Hom.ext (funext fun U => funext fun s => h U s)

@[simp] lemma Shf.comp_app {S T R : Shf Ω} (f : S ⟶ T) (g : T ⟶ R) (U) (s) :
    (f ≫ g).app U s = g.app U (f.app U s) := rfl
@[simp] lemma Shf.id_app (S : Shf Ω) (U) (s : S.obj U) : (𝟙 S : S ⟶ S).app U s = s := rfl

variable {A B C : OSet Ω}

lemma Sec.res_id {U : Ω} (σ : Sec A U) : σ.res le_rfl = σ :=
  Sec.ext <| funext fun x => inf_eq_right.2 (σ.le x)

lemma Sec.res_comp {U V W : Ω} (h₁ : V ≤ U) (h₂ : W ≤ V) (σ : Sec A U) :
    (σ.res h₁).res h₂ = σ.res (h₂.trans h₁) :=
  Sec.ext <| funext fun x => by simp only [Sec.res]; rw [← inf_assoc, inf_eq_left.2 h₂]

/-- `X_Ω` as a sheaf. -/
def secShf (A : OSet Ω) : Shf Ω where
  obj U := Sec A U
  res h σ := σ.res h
  res_id σ := Sec.res_id σ
  res_comp h₁ h₂ σ := Sec.res_comp h₁ h₂ σ
  glue V hU σ compat := by
    have hc : ∀ i j x, V j ⊓ (σ i).s x = V i ⊓ (σ j).s x := fun i j x => by
      have := congrArg (fun t : Sec A (V i ⊓ V j) => t.s x) (compat i j)
      simp only [Sec.res] at this
      calc V j ⊓ (σ i).s x = (V i ⊓ V j) ⊓ (σ i).s x := by
            rw [inf_comm (V i), inf_assoc, inf_eq_right.2 ((σ i).le x)]
        _ = (V i ⊓ V j) ⊓ (σ j).s x := this
        _ = V i ⊓ (σ j).s x := by rw [inf_assoc, inf_eq_right.2 ((σ j).le x)]
    exact sec_glue V hU σ hc

/-- Pushforward of sections along a morphism of Ω-sets: `(f_*σ)(y) = ⨆ₓ σ(x) ∧ f(x, y)`. -/
def Sec.map {U : Ω} (f : A ⟶ B) (σ : Sec A U) : Sec B U where
  s y := ⨆ x, σ.s x ⊓ f.f x y
  h20 y y' := by
    rw [iSup_inf_eq]
    exact iSup_mono fun x => by rw [inf_assoc]; exact inf_le_inf_left _ (f.h20 x y y')
  h21 y y' := by
    rw [iSup_inf_iSup]
    refine iSup_le fun ⟨x, x'⟩ => ?_
    have h1 : σ.s x ⊓ f.f x y ⊓ (σ.s x' ⊓ f.f x' y') ≤ f.f x' y := by
      refine le_trans (le_inf ?_ (inf_le_left.trans inf_le_right)) (f.h19 x x' y)
      exact le_trans (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (σ.h21 x x')
    exact (le_inf h1 (inf_le_right.trans inf_le_right)).trans (f.h21 x' y y')
  sup := by
    rw [iSup_comm]
    simp_rw [← inf_iSup_eq, ← f.h22]
    have hx : ∀ x, σ.s x ≤ A.δ x x := fun x => by simpa using σ.h21 x x
    exact (iSup_congr fun x => inf_eq_left.2 (hx x)).trans σ.sup

lemma Sec.map_res {U V : Ω} (f : A ⟶ B) (h : V ≤ U) (σ : Sec A U) :
    (σ.res h).map f = (σ.map f).res h :=
  Sec.ext <| funext fun y => by
    simp only [Sec.map, Sec.res, inf_iSup_eq, inf_assoc]

lemma Sec.map_id {U : Ω} (σ : Sec A U) : σ.map (𝟙 A) = σ :=
  Sec.ext <| funext fun y => le_antisymm (iSup_le fun x => σ.h20 x y)
    (le_iSup_of_le y (le_inf le_rfl (show σ.s y ≤ A.δ y y by simpa using σ.h21 y y)))

lemma Sec.map_comp {U : Ω} (f : A ⟶ B) (g : B ⟶ C) (σ : Sec A U) :
    σ.map (f ≫ g) = (σ.map f).map g :=
  Sec.ext <| funext fun z => by
    simp only [Sec.map, comp_f, inf_iSup_eq, iSup_inf_eq, inf_assoc]
    exact iSup_comm

/-- The functor `X ↦ X_Ω` from Ω-sets to sheaves on `Ω`. -/
def Fs : OSet Ω ⥤ Shf Ω where
  obj := secShf
  map f := ⟨fun _ σ => σ.map f, fun h σ => Sec.map_res f h σ⟩
  map_id _ := Shf.hom_ext fun _ σ => Sec.map_id σ
  map_comp f g := Shf.hom_ext fun _ σ => Sec.map_comp f g σ

/-! ## `Fs` is faithful and full: singleton sections -/

lemma OSet.le_diag' (A : OSet Ω) (x y : A.X) : A.δ x y ≤ A.δ y y := by
  rw [A.symm]; exact A.le_diag y x

/-- The singleton section `s_x(y) = δ(x, y)` over `δ(x, x)` (the element `x` itself). -/
def single (A : OSet Ω) (x : A.X) : Sec A (A.δ x x) where
  s y := A.δ x y
  h20 y y' := A.trans x y y'
  h21 y y' := by rw [A.symm x y]; exact A.trans y x y'
  sup := le_antisymm (iSup_le fun y => A.le_diag x y) (le_iSup (A.δ x) x)

lemma map_single (f : A ⟶ B) (x : A.X) (y' : B.X) : ((single A x).map f).s y' = f.f x y' :=
  le_antisymm
      (iSup_le fun y => by rw [show (single A x).s y = A.δ y x from A.symm x y]; exact f.h19 y x y')
    (le_iSup_of_le x (le_inf (f.le_left x y') le_rfl))

/-- Every section is locally a singleton: on `σ(x)`, `σ` agrees with `s_x`. -/
lemma Sec.res_eq_single {U : Ω} (σ : Sec A U) (x : A.X) (hx : σ.s x ≤ A.δ x x) :
    σ.res (σ.le x) = (single A x).res hx :=
  Sec.ext <| funext fun y => le_antisymm (le_inf inf_le_left (σ.h21 x y))
    (le_inf inf_le_left (σ.h20 x y))

lemma Sec.le_diag {U : Ω} (σ : Sec A U) (x : A.X) : σ.s x ≤ A.δ x x := by
  simpa using σ.h21 x x

instance Fs_faithful : (Fs (Ω := Ω)).Faithful where
  map_injective {A B} f g h := Hom.ext <| funext fun x => funext fun y' => by
    have := congrArg (fun φ : (Fs.obj A ⟶ Fs.obj B) => (φ.app _ (single A x)).s y') h
    simpa [Fs, map_single] using this

section Full

variable (φ : Fs.obj A ⟶ Fs.obj B)

/-- The morphism of Ω-sets read off a natural transformation on singletons. -/
def ofNat : A ⟶ B where
  f x y' := (φ.app _ (single A x)).s y'
  h19 x x' y' := by
    have key := congrArg (fun t : Sec B _ => t.s y')
      ((φ.nat ((single A x).le x') (single A x)).symm.trans
        (congrArg (φ.app _) ((single A x).res_eq_single x' ((single A x).le_diag x'))) |>.trans
        (φ.nat ((single A x).le_diag x') (single A x')))
    simp only [secShf, Fs, Sec.res] at key
    calc A.δ x x' ⊓ (φ.app _ (single A x)).s y' = A.δ x x' ⊓ (φ.app _ (single A x')).s y' := key
      _ ≤ _ := inf_le_right
  h20 x y y' := (φ.app _ (single A x)).h20 y y'
  h21 x y y' := (φ.app _ (single A x)).h21 y y'
  h22 x := (φ.app _ (single A x)).sup.symm

/-- On `σ(x)`, `φ(σ)` agrees with `φ(s_x)`. -/
lemma ofNat_local {U : Ω} (σ : Sec A U) (x : A.X) (y' : B.X) :
    σ.s x ⊓ (φ.app U σ).s y' = σ.s x ⊓ (ofNat φ).f x y' := by
  have key := congrArg (fun t : Sec B _ => t.s y')
    ((φ.nat (σ.le x) σ).symm.trans (congrArg (φ.app _) (σ.res_eq_single x (σ.le_diag x))) |>.trans
      (φ.nat (σ.le_diag x) (single A x)))
  simp only [secShf, Fs, Sec.res] at key
  exact key

instance Fs_full : (Fs (Ω := Ω)).Full where
  map_surjective {A B} φ := ⟨ofNat φ, Shf.hom_ext fun U σ => Sec.ext <| funext fun y' => by
    change (⨆ x, σ.s x ⊓ (ofNat φ).f x y') = (φ.app U σ).s y'
    rw [← iSup_congr fun x => ofNat_local φ σ x y', ← iSup_inf_eq, σ.sup,
      inf_eq_right.2 ((φ.app U σ).le y')]⟩

end Full

/-! ## `Fs` is essentially surjective: the Ω-set of local sections of a sheaf -/

section EssSurj

variable (S : Shf Ω)

/-- Local sections of `S`. -/
abbrev LS := Σ U : Ω, S.obj U

/-- Where two local sections agree. -/
def Ag (a b : LS S) : Set Ω := {W | ∃ (h₁ : W ≤ a.1) (h₂ : W ≤ b.1), S.res h₁ a.2 = S.res h₂ b.2}

variable {S}

lemma Ag.mono {a b : LS S} {W W' : Ω} (hW : W ∈ Ag S a b) (h : W' ≤ W) : W' ∈ Ag S a b := by
  obtain ⟨h₁, h₂, e⟩ := hW
  exact ⟨h.trans h₁, h.trans h₂, by rw [← S.res_comp h₁ h, ← S.res_comp h₂ h, e]⟩

lemma Ag.symm' {a b : LS S} {W : Ω} (hW : W ∈ Ag S a b) : W ∈ Ag S b a := by
  obtain ⟨h₁, h₂, e⟩ := hW; exact ⟨h₂, h₁, e.symm⟩

/-- `Ag a b` contains its join: by uniqueness of gluing, two sections agreeing on each member of a
family agree on its join. -/
lemma Ag.sSup_mem (a b : LS S) : sSup (Ag S a b) ∈ Ag S a b := by
  have h₁ : sSup (Ag S a b) ≤ a.1 := sSup_le fun W hW => hW.1
  have h₂ : sSup (Ag S a b) ≤ b.1 := sSup_le fun W hW => hW.2.1
  refine ⟨h₁, h₂, ?_⟩
  let V : Ag S a b → Ω := Subtype.val
  have hU : ⨆ i, V i = sSup (Ag S a b) := (sSup_eq_iSup' (Ag S a b)).symm
  let t : ∀ i, S.obj (V i) := fun i => S.res i.2.1 a.2
  obtain ⟨g, -, huniq⟩ := S.glue V hU t (fun i j => by simp only [t, S.res_comp])
  have ha : ∀ i, S.res ((le_iSup V i).trans hU.le) (S.res h₁ a.2) = t i := fun i => by
    simp only [t, S.res_comp]
  have hb : ∀ i, S.res ((le_iSup V i).trans hU.le) (S.res h₂ b.2) = t i := fun i => by
    obtain ⟨_, _, e⟩ := i.2
    simp only [t, S.res_comp]; exact e.symm
  exact (huniq _ ha).trans (huniq _ hb).symm

/-- The fuzzy equality: the largest open on which two local sections agree. -/
def δS (a b : LS S) : Ω := sSup (Ag S a b)

lemma δS_self (a : LS S) : δS a a = a.1 :=
  le_antisymm (sSup_le fun _ h => h.1) (le_sSup ⟨le_rfl, le_rfl, rfl⟩)

/-- **The Ω-set `G S`** of local sections of a sheaf. -/
def G (S : Shf Ω) : OSet Ω where
  X := LS S
  δ := δS
  symm a b := le_antisymm (sSup_le fun _ h => le_sSup (Ag.symm' h))
      (sSup_le fun _ h => le_sSup (Ag.symm' h))
  trans a b c := by
    change sSup (Ag S a b) ⊓ sSup (Ag S b c) ≤ sSup (Ag S a c)
    obtain ⟨h₁, _, e₁⟩ := Ag.mono (Ag.sSup_mem a b)
      (inf_le_left : sSup (Ag S a b) ⊓ sSup (Ag S b c) ≤ _)
    obtain ⟨_, h₄, e₂⟩ := Ag.mono (Ag.sSup_mem b c)
      (inf_le_right : sSup (Ag S a b) ⊓ sSup (Ag S b c) ≤ _)
    exact le_sSup ⟨h₁, h₄, e₁.trans e₂⟩

lemma le_δS {a b : LS S} {W : Ω} (h : W ∈ Ag S a b) : W ≤ (G S).δ a b := le_sSup h

/-- From a section of `S` over `U`: `a ↦ δ((U, s), a)`. -/
def fromS {U : Ω} (s : S.obj U) : Sec (G S) U where
  s a := (G S).δ ⟨U, s⟩ a
  h20 a b := (G S).trans _ a b
  h21 a b := by rw [(G S).symm ⟨U, s⟩ a]; exact (G S).trans a _ b
  sup := le_antisymm (iSup_le fun a => ((G S).le_diag _ a).trans (δS_self ⟨U, s⟩).le)
    (le_iSup_of_le ⟨U, s⟩ (δS_self ⟨U, s⟩).ge)

lemma Sec.le_fst {U : Ω} (σ : Sec (G S) U) (a : LS S) : σ.s a ≤ a.1 :=
  (σ.le_diag a).trans (δS_self a).le

/-- The family of local pieces of a section of `G S`. -/
lemma toS_compat {U : Ω} (σ : Sec (G S) U) (a b : LS S) :
    S.res (inf_le_left : σ.s a ⊓ σ.s b ≤ σ.s a) (S.res (σ.le_fst a) a.2) =
      S.res inf_le_right (S.res (σ.le_fst b) b.2) := by
  obtain ⟨h₁, h₂, e⟩ := Ag.mono (Ag.sSup_mem a b) (σ.h21 a b)
  rw [S.res_comp, S.res_comp, e]

/-- To a section of `S`: glue the local pieces. -/
noncomputable def toS {U : Ω} (σ : Sec (G S) U) : S.obj U :=
  (S.glue (fun a => σ.s a) σ.sup (fun a => S.res (σ.le_fst a) a.2) (toS_compat σ)).exists.choose

lemma toS_spec {U : Ω} (σ : Sec (G S) U) (a : LS S) :
    S.res ((le_iSup (fun a => σ.s a) a).trans σ.sup.le) (toS σ) = S.res (σ.le_fst a) a.2 :=
  (S.glue (fun a => σ.s a) σ.sup (fun a => S.res (σ.le_fst a) a.2)
      (toS_compat σ)).exists.choose_spec a

lemma toS_unique {U : Ω} (σ : Sec (G S) U) (g : S.obj U)
    (hg : ∀ a, S.res ((le_iSup (fun a => σ.s a) a).trans σ.sup.le) g = S.res (σ.le_fst a) a.2) :
    g = toS σ :=
  (S.glue (fun a => σ.s a) σ.sup (fun a => S.res (σ.le_fst a) a.2) (toS_compat σ)).unique hg
    (toS_spec σ)

lemma toS_fromS {U : Ω} (s : S.obj U) : toS (fromS s) = s :=
  (toS_unique _ s fun a => (Ag.sSup_mem ⟨U, s⟩ a).2.2).symm

lemma fromS_toS {U : Ω} (σ : Sec (G S) U) : fromS (toS σ) = σ := by
  refine Sec.ext <| funext fun a => le_antisymm ?_ ?_
  · -- `D = δ((U, g), a)`: on `D ∧ σ(b)` the sections `a` and `b` agree, so `D ∧ σ(b) ≤ σ(a)`.
    change (G S).δ ⟨U, toS σ⟩ a ≤ σ.s a
    obtain ⟨hD₁, hD₂, eD⟩ := Ag.sSup_mem ⟨U, toS σ⟩ a
    set D := sSup (Ag S ⟨U, toS σ⟩ a)
    have hD : D = ⨆ b, D ⊓ σ.s b := by rw [← inf_iSup_eq, σ.sup, inf_eq_left.2 hD₁]
    change D ≤ σ.s a
    rw [hD]
    refine iSup_le fun b => ?_
    have hb : D ⊓ σ.s b ∈ Ag S b a := by
      refine ⟨inf_le_right.trans (σ.le_fst b), inf_le_left.trans hD₂, ?_⟩
      have e1 := congrArg (S.res (inf_le_right : D ⊓ σ.s b ≤ σ.s b)) (toS_spec σ b)
      have e2 := congrArg (S.res (inf_le_left : D ⊓ σ.s b ≤ D)) eD
      simp only [S.res_comp] at e1 e2
      exact e1.symm.trans e2
    exact (le_inf inf_le_right (le_δS hb)).trans (σ.h20 b a)
  · exact le_δS ⟨σ.le a, σ.le_fst a, toS_spec σ a⟩

lemma fromS_res {U V : Ω} (h : V ≤ U) (s : S.obj U) : fromS (S.res h s) = (fromS s).res h := by
  refine Sec.ext <| funext fun a => le_antisymm ?_ ?_
  · refine sSup_le fun W ⟨h₁, h₂, e⟩ => le_inf h₁ (le_δS ⟨h₁.trans h, h₂, ?_⟩)
    rw [← e, S.res_comp]
  · change V ⊓ (G S).δ ⟨U, s⟩ a ≤ (G S).δ ⟨V, S.res h s⟩ a
    obtain ⟨_, h₂, e⟩ := Ag.mono (Ag.sSup_mem ⟨U, s⟩ a)
      (inf_le_right : V ⊓ sSup (Ag S ⟨U, s⟩ a) ≤ _)
    exact le_δS ⟨inf_le_left, h₂, by rw [S.res_comp]; exact e⟩

lemma toS_res {U V : Ω} (h : V ≤ U) (σ : Sec (G S) U) : toS (σ.res h) = S.res h (toS σ) := by
  rw [← fromS_toS σ, ← fromS_res, toS_fromS, toS_fromS]

/-- **The counit**: `Fs (G S) ≅ S`. -/
noncomputable def counitIso (S : Shf Ω) : Fs.obj (G S) ≅ S where
  hom := ⟨fun _ σ => toS σ, fun h σ => toS_res h σ⟩
  inv := ⟨fun _ s => fromS s, fun h s => fromS_res h s⟩
  hom_inv_id := Shf.hom_ext fun _ σ => fromS_toS σ
  inv_hom_id := Shf.hom_ext fun _ s => toS_fromS s

end EssSurj

instance Fs_essSurj : (Fs (Ω := Ω)).EssSurj where
  mem_essImage S := ⟨G S, ⟨counitIso S⟩⟩

/-- **Prop A.2** (Fourman–Scott, p. 123): `X ↦ X_Ω` is an equivalence `Set_Ω ≃ Sh(Ω)`. -/
theorem propA2 : (Fs (Ω := Ω)).IsEquivalence where

end OmegaSet
