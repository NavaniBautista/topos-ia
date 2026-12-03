/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidModel

/-!
# Belfiore–Bennequin, Theorem 2.3: `Π` over a context

For an isofibration `p : E ⥤ B` and a functor `q : X ⥤ E` between groupoids, the dependent product
`Π_p q` is a groupoid over `B`:
* an object over `b` is a section of `q` over the fibre `p⁻¹(b)`: a choice `s e` over each `e` of
  the fibre, functorial along the vertical arrows (`PiObj`);
* a morphism over `β : b ⟶ b'` is a family `θ` indexed by *all* the lifts `φ : e ⟶ e'` of `β`, with
  `θ φ` over `φ`, natural with respect to the vertical arrows of both fibres (`PiHom`);
* composition factors a lift of `β ≫ γ` through Mathlib's chosen cartesian lift of `γ`; the key
  lemma `PiHom.fac_indep` says that the result does not depend on the factorization.

Results: `Π_p q` is a groupoid; evaluation and abstraction satisfy β (`piEv_lam`, by `rfl`) and η
(`piLam_ev`), so evaluation is a universal arrow (`piLam_unique`) and `Π_p q` is the value of the
right adjoint of the pullback `p^★` (second condition of Arndt–Kapulkin); and if `q` is an
isofibration, so is `Π_p q ⥤ B` (`piProj_isIsofibration`, by transport of sections along the chosen
lifts): `Π` preserves types. Over a point (`B = 1`) this is the groupoid of sections of
`GroupoidModel.lean` (`Sect`).
-/

open CategoryTheory Functor

namespace GroupoidModel

universe w

/-! ## Lifts in groupoids -/

section Lifts

variable {E B : Type w} [Groupoid.{w} E] [Groupoid.{w} B] (p : E ⥤ B)

/-- If `χ` lifts `f ≫ g` and `ψ` lifts `g` (same target), then `χ ≫ ψ⁻¹` lifts `f`. -/
lemma isHomLift_comp_inv {R S T : B} (f : R ⟶ S) (g : S ⟶ T) {a b c : E} (χ : a ⟶ c) (ψ : b ⟶ c)
    [p.IsHomLift (f ≫ g) χ] [p.IsHomLift g ψ] : p.IsHomLift f (χ ≫ inv ψ) := by
  have := IsHomLift.comp p (f ≫ g) (inv g) χ (inv ψ)
  simpa using this

/-- Two lifts of the same arrow from the same object differ by a vertical arrow. -/
lemma isHomLift_inv_comp {R S : B} (f : R ⟶ S) {a b c : E} (φ : a ⟶ b) (φ' : a ⟶ c)
    [p.IsHomLift f φ] [p.IsHomLift f φ'] : p.IsHomLift (𝟙 S) (inv φ ≫ φ') := by
  have := IsHomLift.comp p (inv f) f (inv φ) φ'
  simpa using this

/-- If `φ` lifts `f⁻¹` then `φ⁻¹` lifts `f`. -/
lemma isHomLift_inv_of {R S : B} (f : R ⟶ S) {a b : E} (φ : b ⟶ a) [p.IsHomLift (inv f) φ] :
    p.IsHomLift f (inv φ) := by
  have := IsHomLift.inv p (inv f) φ
  simpa using this

/-- If `φ` and `ψ` lift the same arrow and have the same target, `φ ≫ ψ⁻¹` is vertical. -/
lemma isHomLift_comp_inv_self {R S : B} (f : R ⟶ S) {a b c : E} (φ : a ⟶ c) (ψ : b ⟶ c)
    [p.IsHomLift f φ] [p.IsHomLift f ψ] : p.IsHomLift (𝟙 R) (φ ≫ inv ψ) := by
  have := IsHomLift.comp p f (inv f) φ (inv ψ)
  simpa using this

/-- The lifting relation only depends on the arrow of the base. -/
lemma isHomLift_of_eq {R S : B} {f f' : R ⟶ S} (h : f = f') {a b : E} (φ : a ⟶ b)
    [p.IsHomLift f φ] : p.IsHomLift f' φ := h ▸ inferInstance

end Lifts

/-! ## Objects and morphisms of `Π_p q` -/

section Pi

variable {E B X : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] (p : E ⥤ B) (q : X ⥤ E)

/-- An object of `Π_p q` over `b`: a section of `q` over the fibre of `p` over `b`. -/
structure PiObj where
  /-- The point of `B` over which the section lies. -/
  b : B
  /-- The value of the section at each `e` over `b`. -/
  s : ∀ e : E, p.obj e = b → X
  lies : ∀ e h, q.obj (s e h) = e
  /-- The section on the vertical arrows of the fibre over `b`. -/
  vmap : ∀ {e e' : E} (u : e ⟶ e') [p.IsHomLift (𝟙 b) u],
    s e (IsHomLift.domain_eq p (𝟙 b) u) ⟶ s e' (IsHomLift.codomain_eq p (𝟙 b) u)
  vlift : ∀ {e e' : E} (u : e ⟶ e') [p.IsHomLift (𝟙 b) u], q.IsHomLift u (vmap u)
  vid : ∀ (e : E) (h : p.obj e = b), @vmap e e (𝟙 e) (IsHomLift.id h) = 𝟙 _
  vcomp : ∀ {e e' e'' : E} (u : e ⟶ e') (u' : e' ⟶ e'') [p.IsHomLift (𝟙 b) u]
    [p.IsHomLift (𝟙 b) u'], vmap (u ≫ u') = vmap u ≫ vmap u'

variable {p q}

/-- A morphism of `Π_p q` over `β`: a natural family indexed by all the lifts of `β`. -/
structure PiHom (x y : PiObj p q) where
  /-- The arrow of `B` under the morphism. -/
  β : x.b ⟶ y.b
  /-- The component at each lift `φ` of `β`. -/
  θ : ∀ {e e' : E} (φ : e ⟶ e') [p.IsHomLift β φ],
    x.s e (IsHomLift.domain_eq p β φ) ⟶ y.s e' (IsHomLift.codomain_eq p β φ)
  lift : ∀ {e e' : E} (φ : e ⟶ e') [p.IsHomLift β φ], q.IsHomLift φ (θ φ)
  natL : ∀ {e₀ e e' : E} (u : e₀ ⟶ e) (φ : e ⟶ e') [p.IsHomLift (𝟙 x.b) u] [p.IsHomLift β φ],
    θ (u ≫ φ) = x.vmap u ≫ θ φ
  natR : ∀ {e e' e₁ : E} (φ : e ⟶ e') (u : e' ⟶ e₁) [p.IsHomLift β φ] [p.IsHomLift (𝟙 y.b) u],
    θ (φ ≫ u) = θ φ ≫ y.vmap u

namespace PiObj

variable (x : PiObj p q)

lemma vmap_congr {e e' : E} {u u' : e ⟶ e'} (h : u = u') [p.IsHomLift (𝟙 x.b) u]
    [p.IsHomLift (𝟙 x.b) u'] : x.vmap u = x.vmap u' := by
  subst h; rfl

lemma vmap_inv {e e' : E} (u : e ⟶ e') [p.IsHomLift (𝟙 x.b) u] :
    x.vmap (inv u) = inv (x.vmap u) := by
  apply IsIso.eq_inv_of_hom_inv_id
  have := IsHomLift.id (p := p) (IsHomLift.domain_eq p (𝟙 x.b) u)
  rw [← x.vcomp, x.vmap_congr (IsIso.hom_inv_id u), x.vid _ (IsHomLift.domain_eq p (𝟙 x.b) u)]

end PiObj

namespace PiHom

lemma θ_congr {x y : PiObj p q} (f : PiHom x y) {e e' : E} {φ ψ : e ⟶ e'} (h : φ = ψ)
    [p.IsHomLift f.β φ] [p.IsHomLift f.β ψ] : f.θ φ = f.θ ψ := by
  subst h; rfl

lemma ext' {x y : PiObj p q} {f g : PiHom x y} (hβ : f.β = g.β)
    (hθ : ∀ {e e' : E} (φ : e ⟶ e') [p.IsHomLift f.β φ] [p.IsHomLift g.β φ], f.θ φ = g.θ φ) :
    f = g := by
  obtain ⟨β, θ, l, nL, nR⟩ := f
  obtain ⟨β', θ', l', nL', nR'⟩ := g
  obtain rfl : β = β' := hβ
  have : @θ = @θ' := by
    funext e e' φ inst
    exact @hθ e e' φ inst inst
  subst this
  rfl

/-- **Key lemma**: `f.θ φ ≫ g.θ ψ` only depends on the composite `φ ≫ ψ`. Two factorizations differ
by a vertical arrow `v`, which the naturality of `f` and `g` absorbs. -/
lemma fac_indep {x y z : PiObj p q} (f : PiHom x y) (g : PiHom y z) {e m m' e'' : E}
    (φ : e ⟶ m) (ψ : m ⟶ e'') (φ' : e ⟶ m') (ψ' : m' ⟶ e'')
    [p.IsHomLift f.β φ] [p.IsHomLift g.β ψ] [p.IsHomLift f.β φ'] [p.IsHomLift g.β ψ']
    (h : φ ≫ ψ = φ' ≫ ψ') : f.θ φ ≫ g.θ ψ = f.θ φ' ≫ g.θ ψ' := by
  have : p.IsHomLift (𝟙 y.b) (inv φ ≫ φ') := isHomLift_inv_comp p f.β φ φ'
  have h1 : φ' = φ ≫ (inv φ ≫ φ') := by simp
  have h2 : ψ = (inv φ ≫ φ') ≫ ψ' := by
    rw [Category.assoc, ← h]; simp
  rw [f.θ_congr h1, f.natR, g.θ_congr h2, g.natL, Category.assoc]

/-- The identity: `β = 𝟙` and `θ` is the vertical action. -/
abbrev id (x : PiObj p q) : PiHom x x where
  β := 𝟙 x.b
  θ φ _ := x.vmap φ
  lift φ _ := x.vlift φ
  natL u φ _ _ := x.vcomp u φ
  natR φ u _ _ := x.vcomp φ u

variable [p.IsPreFibered]

/-- The chosen (cartesian) lift of `β` ending at `e`. -/
noncomputable abbrev chosen {b b' : B} (β : b ⟶ b') {e : E} (h : p.obj e = b') :
    IsPreFibered.pullbackObj h β ⟶ e :=
  IsPreFibered.pullbackMap h β

/-- The components of a composite, through the chosen lift of `g.β`. -/
noncomputable def compθ {x y z : PiObj p q} (f : PiHom x y) (g : PiHom y z) {e e'' : E}
    (χ : e ⟶ e'') [p.IsHomLift (f.β ≫ g.β) χ] :
    x.s e (IsHomLift.domain_eq p (f.β ≫ g.β) χ) ⟶ z.s e'' (IsHomLift.codomain_eq p (f.β ≫ g.β) χ) :=
  haveI := isHomLift_comp_inv p f.β g.β χ (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))
  f.θ (χ ≫ inv (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))) ≫
    g.θ (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))

/-- The components of a composite, through *any* factorization. -/
lemma compθ_fac {x y z : PiObj p q} (f : PiHom x y) (g : PiHom y z) {e m e'' : E}
    (φ : e ⟶ m) (ψ : m ⟶ e'') (χ : e ⟶ e'') [p.IsHomLift f.β φ] [p.IsHomLift g.β ψ]
    [p.IsHomLift (f.β ≫ g.β) χ] (h : φ ≫ ψ = χ) : compθ f g χ = f.θ φ ≫ g.θ ψ := by
  have := isHomLift_comp_inv p f.β g.β χ (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))
  exact fac_indep f g (χ ≫ inv (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ)))
    (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ)) φ ψ (by simp [h])

/-- Composition. -/
noncomputable def comp {x y z : PiObj p q} (f : PiHom x y) (g : PiHom y z) : PiHom x z where
  β := f.β ≫ g.β
  θ χ _ := compθ f g χ
  lift χ _ := by
    have := isHomLift_comp_inv p f.β g.β χ (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))
    have := f.lift (χ ≫ inv (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ)))
    have := g.lift (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))
    have := IsHomLift.comp q (χ ≫ inv (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ)))
      (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))
      (f.θ (χ ≫ inv (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))))
      (g.θ (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ)))
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at this
    exact this
  natL u χ _ _ := by
    have := isHomLift_comp_inv p f.β g.β χ (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))
    rw [compθ_fac f g (u ≫ (χ ≫ inv (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))))
      (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ)) (u ≫ χ) (by simp), f.natL]
    rw [Category.assoc]
    rfl
  natR χ u _ _ := by
    have := isHomLift_comp_inv p f.β g.β χ (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ))
    rw [compθ_fac f g (χ ≫ inv (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ)))
      (chosen g.β (IsHomLift.codomain_eq p (f.β ≫ g.β) χ) ≫ u) (χ ≫ u) (by simp), g.natR]
    rw [← Category.assoc]
    rfl

/-- Every lift of `β ≫ γ` factors as a lift of `β` followed by a lift of `γ`. -/
lemma exists_fac {b₀ b₁ b₂ : B} (β : b₀ ⟶ b₁) (γ : b₁ ⟶ b₂) {e e'' : E} (χ : e ⟶ e'')
    [p.IsHomLift (β ≫ γ) χ] :
    ∃ (m : E) (φ : e ⟶ m) (ψ : m ⟶ e''), p.IsHomLift β φ ∧ p.IsHomLift γ ψ ∧ φ ≫ ψ = χ := by
  have := isHomLift_comp_inv p β γ χ (chosen γ (IsHomLift.codomain_eq p (β ≫ γ) χ))
  exact ⟨_, _, chosen γ (IsHomLift.codomain_eq p (β ≫ γ) χ), this, inferInstance, by simp⟩

end PiHom

variable [p.IsPreFibered]

namespace PiHom

lemma id_comp' {x y : PiObj p q} (f : PiHom x y) : comp (id x) f = f :=
  ext' (Category.id_comp _) (fun {e e'} χ i₁ _ => by
    have : p.IsHomLift ((id x).β ≫ f.β) χ := i₁
    have := IsHomLift.id (p := p) (IsHomLift.domain_eq p f.β χ)
    change compθ (id x) f χ = f.θ χ
    rw [compθ_fac (id x) f (𝟙 e) χ χ (Category.id_comp _)]
    change x.vmap (𝟙 e) ≫ f.θ χ = f.θ χ
    rw [x.vid _ (IsHomLift.domain_eq p f.β χ), Category.id_comp])

lemma comp_id' {x y : PiObj p q} (f : PiHom x y) : comp f (id y) = f :=
  ext' (Category.comp_id _) (fun {e e'} χ i₁ _ => by
    have : p.IsHomLift (f.β ≫ (id y).β) χ := i₁
    have := IsHomLift.id (p := p) (IsHomLift.codomain_eq p f.β χ)
    change compθ f (id y) χ = f.θ χ
    rw [compθ_fac f (id y) χ (𝟙 e') χ (Category.comp_id _)]
    change f.θ χ ≫ y.vmap (𝟙 e') = f.θ χ
    rw [y.vid _ (IsHomLift.codomain_eq p f.β χ), Category.comp_id])

lemma assoc' {x y z t : PiObj p q} (f : PiHom x y) (g : PiHom y z) (h : PiHom z t) :
    comp (comp f g) h = comp f (comp g h) :=
  ext' (Category.assoc _ _ _) (fun {e e'} χ i₁ i₂ => by
    have : p.IsHomLift ((comp f g).β ≫ h.β) χ := i₁
    have : p.IsHomLift (f.β ≫ (comp g h).β) χ := i₂
    have : p.IsHomLift ((f.β ≫ g.β) ≫ h.β) χ := i₁
    obtain ⟨m₂, φψ, ω, h₁, h₃, hc⟩ := exists_fac (p := p) (f.β ≫ g.β) h.β χ
    obtain ⟨m₁, φ, ψ, h₁', h₂, hc'⟩ := exists_fac (p := p) f.β g.β φψ
    subst hc hc'
    have : p.IsHomLift (comp f g).β (φ ≫ ψ) := IsHomLift.comp p f.β g.β φ ψ
    have : p.IsHomLift (comp g h).β (ψ ≫ ω) := IsHomLift.comp p g.β h.β ψ ω
    have : p.IsHomLift (g.β ≫ h.β) (ψ ≫ ω) := IsHomLift.comp p g.β h.β ψ ω
    change compθ (comp f g) h ((φ ≫ ψ) ≫ ω) = compθ f (comp g h) ((φ ≫ ψ) ≫ ω)
    rw [compθ_fac (comp f g) h (φ ≫ ψ) ω _ rfl,
      compθ_fac f (comp g h) φ (ψ ≫ ω) _ (Category.assoc _ _ _).symm]
    change compθ f g (φ ≫ ψ) ≫ h.θ ω = f.θ φ ≫ compθ g h (ψ ≫ ω)
    rw [compθ_fac f g φ ψ _ rfl, compθ_fac g h ψ ω _ rfl, Category.assoc])

/-- Every arrow ending at `p e` lifts to an arrow into `e`. -/
lemma exists_lift_to {b b' : B} (β : b ⟶ b') {e : E} (h : p.obj e = b') :
    ∃ (m : E) (ρ : m ⟶ e), p.IsHomLift β ρ := ⟨_, chosen β h, inferInstance⟩

/-- The inverse of a morphism of `Π_p q`. -/
noncomputable def symm {x y : PiObj p q} (f : PiHom x y) : PiHom y x where
  β := inv f.β
  θ {e e'} ψ _ :=
    haveI := isHomLift_inv_of p f.β ψ
    inv (f.θ (inv ψ))
  lift ψ _ := by
    have := isHomLift_inv_of p f.β ψ
    have := f.lift (inv ψ)
    have := IsHomLift.inv q (inv ψ) (f.θ (inv ψ))
    simpa using this
  natL u ψ _ _ := by
    have := isHomLift_inv_of p f.β ψ
    have := isHomLift_inv_of p f.β (u ≫ ψ)
    rw [f.θ_congr (IsIso.inv_comp (f := u) (h := ψ)), f.natR, IsIso.inv_comp, y.vmap_inv,
      IsIso.inv_inv]
  natR ψ u _ _ := by
    have := isHomLift_inv_of p f.β ψ
    have := isHomLift_inv_of p f.β (ψ ≫ u)
    rw [f.θ_congr (IsIso.inv_comp (f := ψ) (h := u)), f.natL, IsIso.inv_comp, x.vmap_inv,
      IsIso.inv_inv]

lemma symm_comp {x y : PiObj p q} (f : PiHom x y) : comp (symm f) f = id y :=
  ext' (IsIso.inv_hom_id _) (fun {e e'} χ i₁ i₂ => by
    have : p.IsHomLift ((symm f).β ≫ f.β) χ := i₁
    have : p.IsHomLift (𝟙 y.b) χ := i₂
    obtain ⟨m, ρ, hρ⟩ := exists_lift_to (p := p) f.β (IsHomLift.domain_eq p (𝟙 y.b) χ)
    have : p.IsHomLift (symm f).β (inv ρ) := IsHomLift.inv p f.β ρ
    have : p.IsHomLift f.β (inv (inv ρ)) := isHomLift_inv_of p f.β (inv ρ)
    change compθ (symm f) f χ = y.vmap χ
    rw [compθ_fac (symm f) f (inv ρ) (ρ ≫ χ) χ (by simp)]
    change inv (f.θ (inv (inv ρ))) ≫ f.θ (ρ ≫ χ) = y.vmap χ
    rw [f.θ_congr (IsIso.inv_inv (f := ρ)), f.natR, IsIso.inv_hom_id_assoc])

lemma comp_symm {x y : PiObj p q} (f : PiHom x y) : comp f (symm f) = id x :=
  ext' (IsIso.hom_inv_id _) (fun {e e'} χ i₁ i₂ => by
    have : p.IsHomLift (f.β ≫ (symm f).β) χ := i₁
    have : p.IsHomLift (f.β ≫ inv f.β) χ := i₁
    have : p.IsHomLift (𝟙 x.b) χ := i₂
    obtain ⟨m, ψ, hψ⟩ := exists_lift_to (p := p) (inv f.β) (IsHomLift.codomain_eq p (𝟙 x.b) χ)
    have : p.IsHomLift f.β (χ ≫ inv ψ) := isHomLift_comp_inv p f.β (inv f.β) χ ψ
    have : p.IsHomLift (symm f).β ψ := hψ
    have : p.IsHomLift f.β (inv ψ) := isHomLift_inv_of p f.β ψ
    change compθ f (symm f) χ = x.vmap χ
    rw [compθ_fac f (symm f) (χ ≫ inv ψ) ψ χ (by simp)]
    change f.θ (χ ≫ inv ψ) ≫ inv (f.θ (inv ψ)) = x.vmap χ
    rw [f.natL, Category.assoc, IsIso.hom_inv_id, Category.comp_id])

end PiHom

/-- **`Π_p q` is a groupoid.** (A single instance, so that the pullbacks over it use the same
category structure.) -/
noncomputable instance : Groupoid.{w} (PiObj p q) where
  Hom := PiHom
  id := PiHom.id
  comp := PiHom.comp
  id_comp := PiHom.id_comp'
  comp_id := PiHom.comp_id'
  assoc := PiHom.assoc'
  inv := PiHom.symm
  inv_comp := PiHom.symm_comp
  comp_inv := PiHom.comp_symm

@[simp] lemma PiObj.id_β (x : PiObj p q) : (𝟙 x : x ⟶ x).β = 𝟙 x.b := rfl
@[simp] lemma PiObj.comp_β {x y z : PiObj p q} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).β = f.β ≫ g.β :=
  rfl

lemma PiHom.θ_eq_of_eq {x y : PiObj p q} {f g : x ⟶ y} (h : f = g) {e e' : E} (φ : e ⟶ e')
    [p.IsHomLift f.β φ] [p.IsHomLift g.β φ] : f.θ φ = g.θ φ := by
  subst h; rfl

/-- The projection `Π_p q ⥤ B`. -/
def piProj : PiObj p q ⥤ B where
  obj x := x.b
  map f := f.β
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma piProj_obj (x : PiObj p q) : piProj.obj x = x.b := rfl
@[simp] lemma piProj_map {x y : PiObj p q} (f : x ⟶ y) : piProj.map f = f.β := rfl

/-! ## Evaluation -/

/-- A morphism of the pullback `Π ×_B E` is a lift of its arrow of `Π`. -/
lemma pb_isHomLift {x y : Pb p (piProj (p := p) (q := q))} (u : x ⟶ y) :
    p.IsHomLift u.fst.β u.snd := by
  change p.IsHomLift (piProj.map u.fst) u.snd
  apply IsHomLift.of_commsq p (piProj.map u.fst) u.snd x.h.symm y.h.symm
  rw [← cancel_epi (eqToHom x.h), ← Category.assoc, ← u.w]
  simp only [Category.assoc]
  rw [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, eqToHom_refl, Category.comp_id,
    Category.id_comp]

/-- **Evaluation** `Π ×_B E ⥤ X`: a section evaluated at a point of its fibre. -/
noncomputable def piEv : Pb p (piProj (p := p) (q := q)) ⥤ X where
  obj x := x.a.s x.e x.h.symm
  map {x y} u := haveI : p.IsHomLift u.fst.β u.snd := pb_isHomLift u; u.fst.θ u.snd
  map_id x := x.a.vid x.e x.h.symm
  map_comp {x y z} u v := by
    have : p.IsHomLift u.fst.β u.snd := pb_isHomLift u
    have : p.IsHomLift v.fst.β v.snd := pb_isHomLift v
    have : p.IsHomLift (u.fst.β ≫ v.fst.β) (u.snd ≫ v.snd) := IsHomLift.comp p _ _ _ _
    change PiHom.compθ u.fst v.fst (u.snd ≫ v.snd) = u.fst.θ u.snd ≫ v.fst.θ v.snd
    exact PiHom.compθ_fac u.fst v.fst u.snd v.snd _ rfl

/-- Evaluation lies over `E`. -/
theorem piEv_over : piEv ⋙ q = pbSnd (p := p) (f := piProj (p := p) (q := q)) :=
  CategoryTheory.Functor.ext (fun x => x.a.lies x.e x.h.symm) (fun x y u => by
    have : p.IsHomLift u.fst.β u.snd := pb_isHomLift u
    have := u.fst.lift u.snd
    exact IsHomLift.fac' q u.snd (u.fst.θ u.snd))

/-! ## Abstraction -/

variable {Z : Type w} [Groupoid.{w} Z] {z : Z ⥤ B}

/-- A morphism of the pullback `Z ×_B E` from a lift. -/
def pbMk {c c' : Z} (ζ : c ⟶ c') {e e' : E} (φ : e ⟶ e') (h : z.obj c = p.obj e)
    (h' : z.obj c' = p.obj e') [p.IsHomLift (z.map ζ) φ] :
    (⟨c, e, h⟩ : Pb p z) ⟶ ⟨c', e', h'⟩ :=
  ⟨ζ, φ, by rw [IsHomLift.fac' p (z.map ζ) φ]; simp⟩

omit [p.IsPreFibered] in
@[simp] lemma pbMk_fst {c c' : Z} (ζ : c ⟶ c') {e e' : E} (φ : e ⟶ e') (h : z.obj c = p.obj e)
    (h' : z.obj c' = p.obj e') [p.IsHomLift (z.map ζ) φ] : (pbMk ζ φ h h').fst = ζ := rfl
omit [p.IsPreFibered] in
@[simp] lemma pbMk_snd {c c' : Z} (ζ : c ⟶ c') {e e' : E} (φ : e ⟶ e') (h : z.obj c = p.obj e)
    (h' : z.obj c' = p.obj e') [p.IsHomLift (z.map ζ) φ] : (pbMk ζ φ h h').snd = φ := rfl

omit [p.IsPreFibered] in
/-- A functor over `E` sends each morphism of the pullback to a lift of its second component. -/
lemma map_isHomLift (G : Pb p z ⥤ X) (hG : G ⋙ q = pbSnd) {x y : Pb p z} (m : x ⟶ y) :
    q.IsHomLift m.snd (G.map m) := by
  apply IsHomLift.of_fac' q m.snd (G.map m) (Functor.congr_obj hG x) (Functor.congr_obj hG y)
  have := Functor.congr_hom hG m
  rw [Functor.comp_map] at this
  exact this

/-- The object part of `λ G`: the section `e ↦ G(c, e)` over the fibre of `z c`. -/
abbrev piLamObj (G : Pb p z ⥤ X) (hG : G ⋙ q = pbSnd) (c : Z) : PiObj p q where
  b := z.obj c
  s e h := G.obj ⟨c, e, h.symm⟩
  lies e h := Functor.congr_obj hG ⟨c, e, h.symm⟩
  vmap {e e'} u _ :=
    haveI : p.IsHomLift (z.map (𝟙 c)) u := isHomLift_of_eq p (z.map_id c).symm u
    G.map (pbMk (𝟙 c) u (IsHomLift.domain_eq p (𝟙 (z.obj c)) u).symm
      (IsHomLift.codomain_eq p (𝟙 (z.obj c)) u).symm)
  vlift {e e'} u _ := by
    have : p.IsHomLift (z.map (𝟙 c)) u := isHomLift_of_eq p (z.map_id c).symm u
    exact map_isHomLift G hG (pbMk (𝟙 c) u (IsHomLift.domain_eq p (𝟙 (z.obj c)) u).symm
      (IsHomLift.codomain_eq p (𝟙 (z.obj c)) u).symm)
  vid e h := G.map_id _
  vcomp {e e' e''} u u' _ _ := by
    have : p.IsHomLift (z.map (𝟙 c)) u := isHomLift_of_eq p (z.map_id c).symm u
    have : p.IsHomLift (z.map (𝟙 c)) u' := isHomLift_of_eq p (z.map_id c).symm u'
    have : p.IsHomLift (z.map (𝟙 c)) (u ≫ u') := isHomLift_of_eq p (z.map_id c).symm _
    rw [← G.map_comp]
    exact congrArg G.map (Pb.hom_ext (by simp) rfl)

/-- The morphism part of `λ G`: the family `φ ↦ G(ζ, φ)` indexed by the lifts of `z ζ`. -/
abbrev piLamMap (G : Pb p z ⥤ X) (hG : G ⋙ q = pbSnd) {c c' : Z} (ζ : c ⟶ c') :
    PiHom (piLamObj G hG c) (piLamObj G hG c') where
  β := z.map ζ
  θ {e e'} φ _ := G.map (pbMk ζ φ (IsHomLift.domain_eq p (z.map ζ) φ).symm
    (IsHomLift.codomain_eq p (z.map ζ) φ).symm)
  lift φ _ := map_isHomLift G hG (pbMk ζ φ (IsHomLift.domain_eq p (z.map ζ) φ).symm
    (IsHomLift.codomain_eq p (z.map ζ) φ).symm)
  natL {e₀ e e'} u φ _ _ := by
    have : p.IsHomLift (z.map (𝟙 c)) u := isHomLift_of_eq p (z.map_id c).symm u
    rw [← G.map_comp]
    exact congrArg G.map (Pb.hom_ext (by simp) rfl)
  natR {e e' e₁} φ u _ _ := by
    have : p.IsHomLift (z.map (𝟙 c')) u := isHomLift_of_eq p (z.map_id c').symm u
    rw [← G.map_comp]
    exact congrArg G.map (Pb.hom_ext (by simp) rfl)

/-- **Abstraction** `λ`: a functor `G : Z ×_B E ⥤ X` over `E` gives a functor `Z ⥤ Π_p q` over `B`.
-/
noncomputable def piLam (G : Pb p z ⥤ X) (hG : G ⋙ q = pbSnd) : Z ⥤ PiObj p q where
  obj := piLamObj G hG
  map := piLamMap G hG
  map_id c := PiHom.ext' (z.map_id c) (fun φ _ _ => rfl)
  map_comp {c c' c''} ζ ζ' := PiHom.ext' (z.map_comp ζ ζ') (fun {e e''} χ i₁ i₂ => by
    have : p.IsHomLift (z.map ζ ≫ z.map ζ') χ := i₂
    obtain ⟨m, φ, ψ, h₁, h₂, hc⟩ := PiHom.exists_fac (p := p) (z.map ζ) (z.map ζ') χ
    subst hc
    have : p.IsHomLift (piLamMap G hG ζ).β φ := h₁
    have : p.IsHomLift (piLamMap G hG ζ').β ψ := h₂
    have : p.IsHomLift ((piLamMap G hG ζ).β ≫ (piLamMap G hG ζ').β) (φ ≫ ψ) := i₂
    change (piLamMap G hG (ζ ≫ ζ')).θ (φ ≫ ψ) =
      PiHom.compθ (piLamMap G hG ζ) (piLamMap G hG ζ') (φ ≫ ψ)
    rw [PiHom.compθ_fac (piLamMap G hG ζ) (piLamMap G hG ζ') φ ψ _ rfl, ← G.map_comp]
    exact congrArg G.map (Pb.hom_ext rfl rfl))

/-- `λ G` lies over `z`. -/
theorem piLam_proj (G : Pb p z ⥤ X) (hG : G ⋙ q = pbSnd) : piLam G hG ⋙ piProj = z := rfl

/-- A functor `H : Z ⥤ Π_p q` over `z` induces `Z ×_B E ⥤ Π ×_B E`. -/
noncomputable def piMap (H : Z ⥤ PiObj p q) (hH : H ⋙ piProj = z) :
    Pb p z ⥤ Pb p (piProj (p := p) (q := q)) :=
  pbLift (pbFst ⋙ H) pbSnd (by rw [Functor.assoc, hH]; exact pb_comm)

/-- **β-rule**: evaluating an abstraction gives back the original functor. -/
theorem piEv_lam (G : Pb p z ⥤ X) (hG : G ⋙ q = pbSnd) :
    piMap (piLam G hG) (piLam_proj G hG) ⋙ piEv = G := rfl

/-! ## The η-rule -/

omit [p.IsPreFibered] in
/-- Two objects of `Π` with the same fibre data and pointwise equal vertical actions are equal. -/
lemma PiObj.eq_mk_of_vmap (x : PiObj p q)
    (v : ∀ {e e' : E} (u : e ⟶ e') [p.IsHomLift (𝟙 x.b) u],
      x.s e (IsHomLift.domain_eq p (𝟙 x.b) u) ⟶ x.s e' (IsHomLift.codomain_eq p (𝟙 x.b) u))
    (vl : ∀ {e e' : E} (u : e ⟶ e') [p.IsHomLift (𝟙 x.b) u], q.IsHomLift u (v u))
    (vi : ∀ (e : E) (h : p.obj e = x.b), @v e e (𝟙 e) (IsHomLift.id h) = 𝟙 _)
    (vc : ∀ {e e' e'' : E} (u : e ⟶ e') (u' : e' ⟶ e'') [p.IsHomLift (𝟙 x.b) u]
      [p.IsHomLift (𝟙 x.b) u'], v (u ≫ u') = v u ≫ v u')
    (hv : ∀ {e e' : E} (u : e ⟶ e') [p.IsHomLift (𝟙 x.b) u], v u = x.vmap u) :
    (⟨x.b, x.s, x.lies, v, vl, vi, vc⟩ : PiObj p q) = x := by
  obtain rfl : @v = @PiObj.vmap _ _ _ _ _ _ _ _ x := by
    funext e e' u inst
    exact hv u
  rfl

lemma PiObj.eqToHom_β {x y : PiObj p q} (h : x = y) :
    (eqToHom h).β = eqToHom (congrArg PiObj.b h) := by
  subst h; rfl

/-- The components of a morphism conjugated by `eqToHom`s. -/
lemma PiHom.eqToHom_comp_θ {x x' y y' : PiObj p q} (h : x = x') (f : x' ⟶ y') (h' : y' = y)
    {e e' : E} (χ : e ⟶ e') [p.IsHomLift (eqToHom h ≫ f ≫ eqToHom h').β χ] [p.IsHomLift f.β χ] :
    (eqToHom h ≫ f ≫ eqToHom h').θ χ =
      eqToHom (by subst h; rfl) ≫ f.θ χ ≫ eqToHom (by subst h'; rfl) := by
  subst h h'
  rw [PiHom.θ_eq_of_eq (show eqToHom rfl ≫ f ≫ eqToHom rfl = f by simp) χ]
  simp

/-- Evaluation after `H ×_B E` lies over `E`. -/
theorem piEv_map_over (H : Z ⥤ PiObj p q) :
    (piMap H rfl ⋙ piEv) ⋙ q = pbSnd (p := p) (f := H ⋙ piProj) := by
  rw [Functor.assoc, piEv_over]
  rfl

/-- The objects in the η-rule: only the vertical action needs `H.map_id`. -/
theorem piLam_ev_obj (H : Z ⥤ PiObj p q) (c : Z) :
    (piLam (piMap H rfl ⋙ piEv) (piEv_map_over H)).obj c = H.obj c := by
  let L := (piLam (piMap H rfl ⋙ piEv) (piEv_map_over H)).obj c
  exact PiObj.eq_mk_of_vmap (H.obj c) (@PiObj.vmap _ _ _ _ _ _ _ _ L)
    (@PiObj.vlift _ _ _ _ _ _ _ _ L) L.vid (@PiObj.vcomp _ _ _ _ _ _ _ _ L) (fun {e e'} u _ => by
      have : p.IsHomLift (H.map (𝟙 c)).β u := isHomLift_of_eq p (f := 𝟙 (H.obj c).b) (by simp) u
      exact PiHom.θ_eq_of_eq (H.map_id c) u)

/-- **η-rule**: every functor `H : Z ⥤ Π_p q` is the abstraction of its evaluation. With the β-rule,
`λ` and evaluation are inverse bijections between functors `Z ⥤ Π_p q` over `B` and functors
`Z ×_B E ⥤ X` over `E`: the adjunction `p^★ ⊣ Π_p` (second condition of Arndt–Kapulkin). -/
theorem piLam_ev (H : Z ⥤ PiObj p q) : piLam (piMap H rfl ⋙ piEv) (piEv_map_over H) = H := by
  refine CategoryTheory.Functor.ext (piLam_ev_obj H)
    (fun c c' ζ => PiHom.ext' ?_ (fun {e e'} χ i₁ i₂ => ?_))
  · rw [PiObj.comp_β, PiObj.comp_β, PiObj.eqToHom_β, PiObj.eqToHom_β]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · have : p.IsHomLift (H.map ζ).β χ := i₁
    rw [PiHom.eqToHom_comp_θ]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- **Universal property of evaluation**, uniqueness: a functor `H : Z ⥤ Π_p q` over `B` is
determined by its evaluation. With the β-rule (existence), `piEv` is a universal arrow from `p^★` to
`q`, so `Π_p q` is the value at `q` of the right adjoint of the pullback `p^★`. -/
theorem piLam_unique (H : Z ⥤ PiObj p q) (G : Pb p (H ⋙ piProj) ⥤ X) (hG : G ⋙ q = pbSnd)
    (h : piMap H rfl ⋙ piEv = G) : H = piLam G hG := by
  subst h
  exact (piLam_ev H).symm

/-! ## `Π` preserves types: `Π_p q ⥤ B` is an isofibration when `q` is -/

namespace PiObj

variable (x : PiObj p q)

omit [p.IsPreFibered] in
/-- Conjugating the vertical action: composition. -/
lemma conj_comp {t₁ t₂ t₃ : E} (w₁ : t₁ ⟶ t₂) (w₂ : t₂ ⟶ t₃) (W : t₁ ⟶ t₃)
    [p.IsHomLift (𝟙 x.b) w₁] [p.IsHomLift (𝟙 x.b) w₂] [p.IsHomLift (𝟙 x.b) W]
    {s₁ s₂ s₃ : X} (κ₁ : s₁ ⟶ x.s t₁ (IsHomLift.domain_eq p (𝟙 x.b) w₁))
    (κ₂ : s₂ ⟶ x.s t₂ (IsHomLift.codomain_eq p (𝟙 x.b) w₁))
    (κ₃ : s₃ ⟶ x.s t₃ (IsHomLift.codomain_eq p (𝟙 x.b) w₂)) (h : W = w₁ ≫ w₂) :
    κ₁ ≫ x.vmap W ≫ inv κ₃ = (κ₁ ≫ x.vmap w₁ ≫ inv κ₂) ≫ (κ₂ ≫ x.vmap w₂ ≫ inv κ₃) := by
  rw [x.vmap_congr h, x.vcomp]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]

omit [p.IsPreFibered] in
/-- Conjugating the vertical action: identity. -/
lemma conj_id {t : E} (w : t ⟶ t) [p.IsHomLift (𝟙 x.b) w] {s : X}
    (κ : s ⟶ x.s t (IsHomLift.domain_eq p (𝟙 x.b) w)) (h : w = 𝟙 t) :
    κ ≫ x.vmap w ≫ inv κ = 𝟙 s := by
  have := IsHomLift.id (p := p) (IsHomLift.domain_eq p (𝟙 x.b) w)
  rw [x.vmap_congr h, x.vid _ (IsHomLift.domain_eq p (𝟙 x.b) w)]
  simp

omit [p.IsPreFibered] in
/-- Conjugating the vertical action: the naturality square of the transport arrow. -/
lemma conj_natR {t₀ t₁ t₂ : E} (a : t₀ ⟶ t₁) (c : t₁ ⟶ t₂) (A : t₀ ⟶ t₂)
    [p.IsHomLift (𝟙 x.b) a] [p.IsHomLift (𝟙 x.b) c] [p.IsHomLift (𝟙 x.b) A] {s₁ s₂ : X}
    (κ₁ : s₁ ⟶ x.s t₁ (IsHomLift.codomain_eq p (𝟙 x.b) a))
    (κ₂ : s₂ ⟶ x.s t₂ (IsHomLift.codomain_eq p (𝟙 x.b) c)) (h : A = a ≫ c) :
    x.vmap A ≫ inv κ₂ = (x.vmap a ≫ inv κ₁) ≫ (κ₁ ≫ x.vmap c ≫ inv κ₂) := by
  rw [x.vmap_congr h, x.vcomp]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]

variable [q.IsPreFibered] {b' : B} (β : x.b ⟶ b')

/-- The chosen lift of `β` into `e'`; its source lies over `x.b`. -/
noncomputable abbrev trψ {e' : E} (h' : p.obj e' = b') : IsPreFibered.pullbackObj h' β ⟶ e' :=
  PiHom.chosen β h'

omit [q.IsPreFibered] in
lemma trψ_src {e' : E} (h' : p.obj e' = b') : p.obj (IsPreFibered.pullbackObj h' β) = x.b :=
  IsPreFibered.pullbackObj_proj h' β

/-- The transported point over `e'`: the source of the chosen lift, by `q`, of `ψ⁻¹` into `x`. -/
noncomputable abbrev trS {e' : E} (h' : p.obj e' = b') : X :=
  IsPreFibered.pullbackObj (x.lies _ (x.trψ_src β h')) (inv (x.trψ β h'))

/-- The chosen arrow from the transported point back to `x`, over `ψ⁻¹`. -/
noncomputable abbrev trκ {e' : E} (h' : p.obj e' = b') : x.trS β h' ⟶ x.s _ (x.trψ_src β h') :=
  IsPreFibered.pullbackMap (x.lies _ (x.trψ_src β h')) (inv (x.trψ β h'))

lemma trS_proj {e' : E} (h' : p.obj e' = b') : q.obj (x.trS β h') = e' :=
  IsPreFibered.pullbackObj_proj _ _

omit [q.IsPreFibered] in
/-- A vertical arrow over `b'`, conjugated by the chosen lifts of `β`, is vertical over `x.b`. -/
lemma conj_vert {e₁ e₂ : E} (v : e₁ ⟶ e₂) [p.IsHomLift (𝟙 b') v] (h₁ : p.obj e₁ = b')
    (h₂ : p.obj e₂ = b') : p.IsHomLift (𝟙 x.b) (x.trψ β h₁ ≫ v ≫ inv (x.trψ β h₂)) := by
  have := IsHomLift.comp p β (inv β) (x.trψ β h₁) (v ≫ inv (x.trψ β h₂))
  simpa using this

/-- **Transport** of a section along `β : x.b ⟶ b'`. -/
noncomputable abbrev transport : PiObj p q where
  b := b'
  s e' h' := x.trS β h'
  lies e' h' := x.trS_proj β h'
  vmap {e₁ e₂} v _ :=
    haveI := x.conj_vert β v (IsHomLift.domain_eq p (𝟙 b') v) (IsHomLift.codomain_eq p (𝟙 b') v)
    x.trκ β (IsHomLift.domain_eq p (𝟙 b') v) ≫
      x.vmap (x.trψ β (IsHomLift.domain_eq p (𝟙 b') v) ≫ v ≫
        inv (x.trψ β (IsHomLift.codomain_eq p (𝟙 b') v))) ≫
      inv (x.trκ β (IsHomLift.codomain_eq p (𝟙 b') v))
  vlift {e₁ e₂} v _ := by
    have h₁ := IsHomLift.domain_eq p (𝟙 b') v
    have h₂ := IsHomLift.codomain_eq p (𝟙 b') v
    have := x.conj_vert β v h₁ h₂
    have := x.vlift (x.trψ β h₁ ≫ v ≫ inv (x.trψ β h₂))
    have := isHomLift_inv_of q (x.trψ β h₂) (x.trκ β h₂)
    exact isHomLift_of_eq q
      (f := inv (x.trψ β h₁) ≫ (x.trψ β h₁ ≫ v ≫ inv (x.trψ β h₂)) ≫ x.trψ β h₂) (by simp) _
  vid e' h' := by
    have := IsHomLift.id (p := p) h'
    have := x.conj_vert β (𝟙 e') h' h'
    exact x.conj_id _ _ (by simp)
  vcomp {e₁ e₂ e₃} v v' _ _ := by
    have h₁ := IsHomLift.domain_eq p (𝟙 b') v
    have h₂ := IsHomLift.codomain_eq p (𝟙 b') v
    have h₃ := IsHomLift.codomain_eq p (𝟙 b') v'
    have := x.conj_vert β v h₁ h₂
    have := x.conj_vert β v' h₂ h₃
    have := x.conj_vert β (v ≫ v') h₁ h₃
    exact x.conj_comp _ _ _ _ _ _ (by simp)

/-- The arrow `x ⟶ transport x β` of `Π_p q`, over `β`. -/
noncomputable def toTransport : PiHom x (x.transport β) where
  β := β
  θ {e e'} φ _ :=
    haveI := isHomLift_comp_inv_self p β φ (x.trψ β (IsHomLift.codomain_eq p β φ))
    x.vmap (φ ≫ inv (x.trψ β (IsHomLift.codomain_eq p β φ))) ≫
      inv (x.trκ β (IsHomLift.codomain_eq p β φ))
  lift {e e'} φ _ := by
    have h' := IsHomLift.codomain_eq p β φ
    have := isHomLift_comp_inv_self p β φ (x.trψ β h')
    have := x.vlift (φ ≫ inv (x.trψ β h'))
    have := isHomLift_inv_of q (x.trψ β h') (x.trκ β h')
    exact isHomLift_of_eq q (f := (φ ≫ inv (x.trψ β h')) ≫ x.trψ β h') (by simp) _
  natL {e₀ e e'} u φ _ _ := by
    have h' := IsHomLift.codomain_eq p β φ
    have := isHomLift_comp_inv_self p β φ (x.trψ β h')
    have := isHomLift_comp_inv_self p β (u ≫ φ) (x.trψ β h')
    rw [x.vmap_congr (Category.assoc u φ (inv (x.trψ β h'))), x.vcomp, Category.assoc]
  natR {e e₁ e₂} φ v _ _ := by
    have h₁ := IsHomLift.codomain_eq p β φ
    have h₂ := IsHomLift.codomain_eq p (𝟙 b') v
    have := isHomLift_comp_inv_self p β φ (x.trψ β h₁)
    have := isHomLift_comp_inv_self p β (φ ≫ v) (x.trψ β h₂)
    have := x.conj_vert β v h₁ h₂
    exact x.conj_natR _ _ _ _ _ (by simp)

end PiObj

/-- **`Π` preserves types**: if `q` is an isofibration, so is `Π_p q ⥤ B`. -/
theorem piProj_isIsofibration [q.IsPreFibered] : IsIsofibration (piProj (p := p) (q := q)) :=
  fun x _ β => ⟨x.transport β, x.toTransport β, rfl, by
    change β ≫ eqToHom rfl = β
    rw [eqToHom_refl]
    exact Category.comp_id β⟩

/-- The same, as Mathlib's prefibration: `Π`-types can be formed again over `Π_p q`. -/
instance [q.IsPreFibered] : (piProj (p := p) (q := q)).IsPreFibered :=
  (isIsofibration_iff_isPreFibered _).1 piProj_isIsofibration

end Pi

end GroupoidModel
