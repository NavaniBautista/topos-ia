/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.GroupoidSplitML

/-!
# Theorem 2.3 over the poset of a network: `Π` of split types is split

The transport of a section along an arrow of the base, computed with the chosen lifts of *cleavages*
(instead of Mathlib's chosen cartesian lifts), so that it commutes with the restrictions when the
cleavages do.
-/

open CategoryTheory Functor Opposite

namespace GroupoidModel

universe w

/-! ## Transport along cleavages -/

section TransportC

variable {E B X : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X] {p : E ⥤ B} {q : X ⥤ E}
  (cp : Cleavage p) (cq : Cleavage q)

namespace PiObj

variable (σ : PiObj p q) {b' : B} (β : σ.b ⟶ b')

/-- The chosen `p`-lift of `β⁻¹` out of a point `e'` over `b'`. -/
noncomputable abbrev cψ {e' : E} (h' : p.obj e' = b') : NLift p e' (eqToHom h' ≫ inv β) :=
  cp.lift e' (eqToHom h' ≫ inv β)

instance cψ_lift {e' : E} (h' : p.obj e' = b') : p.IsHomLift (inv β) (σ.cψ cp β h').κ := by
  have := (σ.cψ cp β h').lies
  exact (IsHomLift.lift_eqToHom_comp_iff p (inv β) _ h').1 this

lemma cψ_src {e' : E} (h' : p.obj e' = b') : p.obj (σ.cψ cp β h').y = σ.b :=
  IsHomLift.codomain_eq p (inv β) (σ.cψ cp β h').κ

/-- The chosen `q`-lift of `ψ⁻¹` out of the section at the source of `ψ`. -/
noncomputable abbrev cκ {e' : E} (h' : p.obj e' = b') :=
  cq.lift (σ.s _ (σ.cψ_src cp β h')) (eqToHom (σ.lies _ _) ≫ inv (σ.cψ cp β h').κ)

instance cκ_lift {e' : E} (h' : p.obj e' = b') :
    q.IsHomLift (inv (σ.cψ cp β h').κ) (σ.cκ cp cq β h').κ := by
  have := (σ.cκ cp cq β h').lies
  exact (IsHomLift.lift_eqToHom_comp_iff q _ _ _).1 this

lemma cκ_proj {e' : E} (h' : p.obj e' = b') : q.obj (σ.cκ cp cq β h').y = e' :=
  IsHomLift.codomain_eq q (inv (σ.cψ cp β h').κ) (σ.cκ cp cq β h').κ

/-- A vertical arrow over `b'`, conjugated by the chosen lifts, is vertical over `σ.b`. -/
lemma cvert {e₁ e₂ : E} (v : e₁ ⟶ e₂) [p.IsHomLift (𝟙 b') v] (h₁ : p.obj e₁ = b')
    (h₂ : p.obj e₂ = b') :
    p.IsHomLift (𝟙 σ.b) (inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ) := by
  have := IsHomLift.inv p (inv β) (σ.cψ cp β h₁).κ
  have := IsHomLift.comp p (inv (inv β)) (𝟙 b' ≫ inv β) (inv (σ.cψ cp β h₁).κ)
    (v ≫ (σ.cψ cp β h₂).κ)
  simpa using this

/-- An arrow over `β`, followed by the chosen lift, is vertical over `σ.b`. -/
lemma cvert' {e e' : E} (φ : e ⟶ e') [p.IsHomLift β φ] (h' : p.obj e' = b') :
    p.IsHomLift (𝟙 σ.b) (φ ≫ (σ.cψ cp β h').κ) := by
  have := IsHomLift.comp p β (inv β) φ (σ.cψ cp β h').κ
  simpa using this

/-- **Transport** of a section along `β`, with the lifts of the cleavages. -/
noncomputable abbrev transportC : PiObj p q where
  b := b'
  s e' h' := (σ.cκ cp cq β h').y
  lies e' h' := σ.cκ_proj cp cq β h'
  vmap {e₁ e₂} v _ :=
    haveI := σ.cvert cp β v (IsHomLift.domain_eq p (𝟙 b') v) (IsHomLift.codomain_eq p (𝟙 b') v)
    inv (σ.cκ cp cq β (IsHomLift.domain_eq p (𝟙 b') v)).κ ≫
      σ.vmap (inv (σ.cψ cp β (IsHomLift.domain_eq p (𝟙 b') v)).κ ≫ v ≫
        (σ.cψ cp β (IsHomLift.codomain_eq p (𝟙 b') v)).κ) ≫
      (σ.cκ cp cq β (IsHomLift.codomain_eq p (𝟙 b') v)).κ
  vlift {e₁ e₂} v _ := by
    have h₁ := IsHomLift.domain_eq p (𝟙 b') v
    have h₂ := IsHomLift.codomain_eq p (𝟙 b') v
    have := σ.cvert cp β v h₁ h₂
    have := σ.vlift (inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ)
    have := isHomLift_inv_of q (σ.cψ cp β h₁).κ (σ.cκ cp cq β h₁).κ
    have := IsHomLift.comp q (inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ) (inv (σ.cψ cp β h₂).κ)
      (σ.vmap (inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ)) (σ.cκ cp cq β h₂).κ
    have := IsHomLift.comp q (σ.cψ cp β h₁).κ
      ((inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ) ≫ inv (σ.cψ cp β h₂).κ)
      (inv (σ.cκ cp cq β h₁).κ)
      (σ.vmap (inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ) ≫ (σ.cκ cp cq β h₂).κ)
    exact isHomLift_of_eq q (f := (σ.cψ cp β h₁).κ ≫
      ((inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ) ≫ inv (σ.cψ cp β h₂).κ)) (by simp) _
  vid e' h' := by
    have := IsHomLift.id (p := p) h'
    have := σ.cvert cp β (𝟙 e') h' h'
    have hv : inv (σ.cψ cp β h').κ ≫ 𝟙 e' ≫ (σ.cψ cp β h').κ = 𝟙 _ := by simp
    have := IsHomLift.id (p := p) (σ.cψ_src cp β h')
    rw [σ.vmap_congr hv, σ.vid _ (σ.cψ_src cp β h')]
    simp
  vcomp {e₁ e₂ e₃} v v' _ _ := by
    have h₁ := IsHomLift.domain_eq p (𝟙 b') v
    have h₂ := IsHomLift.codomain_eq p (𝟙 b') v
    have h₃ := IsHomLift.codomain_eq p (𝟙 b') v'
    have := σ.cvert cp β v h₁ h₂
    have := σ.cvert cp β v' h₂ h₃
    have := σ.cvert cp β (v ≫ v') h₁ h₃
    have hv : inv (σ.cψ cp β h₁).κ ≫ (v ≫ v') ≫ (σ.cψ cp β h₃).κ =
        (inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ) ≫
          (inv (σ.cψ cp β h₂).κ ≫ v' ≫ (σ.cψ cp β h₃).κ) := by simp
    rw [σ.vmap_congr hv, σ.vcomp]
    simp

/-- The arrow `σ ⟶ transportC σ β` of `Π_p q`, over `β`. -/
noncomputable def toTransportC : PiHom σ (σ.transportC cp cq β) where
  β := β
  θ {e e'} φ hφ :=
    haveI := hφ
    haveI := σ.cvert' cp β φ (IsHomLift.codomain_eq p β φ)
    σ.vmap (φ ≫ (σ.cψ cp β (IsHomLift.codomain_eq p β φ)).κ) ≫
      (σ.cκ cp cq β (IsHomLift.codomain_eq p β φ)).κ
  lift {e e'} φ hφ := by
    have := hφ
    have h' := IsHomLift.codomain_eq p β φ
    have := σ.cvert' cp β φ h'
    have := σ.vlift (φ ≫ (σ.cψ cp β h').κ)
    have := IsHomLift.comp q (φ ≫ (σ.cψ cp β h').κ) (inv (σ.cψ cp β h').κ)
      (σ.vmap (φ ≫ (σ.cψ cp β h').κ)) (σ.cκ cp cq β h').κ
    exact isHomLift_of_eq q (f := (φ ≫ (σ.cψ cp β h').κ) ≫ inv (σ.cψ cp β h').κ) (by simp) _
  natL {e₀ e e'} u φ hu hφ := by
    have := hu
    have := hφ
    have h' := IsHomLift.codomain_eq p β φ
    have := σ.cvert' cp β φ h'
    have := σ.cvert' cp β (u ≫ φ) h'
    rw [σ.vmap_congr (Category.assoc u φ (σ.cψ cp β h').κ), σ.vcomp, Category.assoc]
  natR {e e₁ e₂} φ v hφ hv := by
    have := hφ
    have := hv
    have h₁ := IsHomLift.codomain_eq p β φ
    have h₂ := IsHomLift.codomain_eq p (𝟙 b') v
    have := σ.cvert' cp β φ h₁
    have := σ.cvert' cp β (φ ≫ v) h₂
    have := σ.cvert cp β v h₁ h₂
    have hv : (φ ≫ v) ≫ (σ.cψ cp β h₂).κ =
        (φ ≫ (σ.cψ cp β h₁).κ) ≫ (inv (σ.cψ cp β h₁).κ ≫ v ≫ (σ.cψ cp β h₂).κ) := by simp
    change _ = _ ≫ inv (σ.cκ cp cq β h₁).κ ≫ _ ≫ _
    rw [σ.vmap_congr hv, σ.vcomp]
    simp

end PiObj

/-! ### Congruence and normality -/

lemma heq_inv_comp_comp_of_heq_id {C : Type*} [Groupoid C] {a₁ b₁ a₂ b₂ : C} (K₁ : a₁ ⟶ b₁)
    (K₂ : a₂ ⟶ b₂) (hb₁ : b₁ = a₁) (hb₂ : b₂ = a₂) (h₁ : HEq K₁ (𝟙 a₁)) (h₂ : HEq K₂ (𝟙 a₂))
    (m : a₁ ⟶ a₂) : HEq (inv K₁ ≫ m ≫ K₂) m := by
  subst hb₁ hb₂
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  simp

lemma heq_comp_of_heq_id {C : Type*} [Category C] {a a₂ b₂ : C} (K : a₂ ⟶ b₂) (hb : b₂ = a₂)
    (h : HEq K (𝟙 a₂)) (m : a ⟶ a₂) : HEq (m ≫ K) m := by
  subst hb
  obtain rfl := eq_of_heq h
  simp

namespace PiObj

lemma s_congr (σ : PiObj p q) {e e' : E} (h : e = e') (he : p.obj e = σ.b) (he' : p.obj e' = σ.b) :
    σ.s e he = σ.s e' he' := by
  subst h; rfl

lemma vmap_heq (σ : PiObj p q) {e₁ e₂ e₁' e₂' : E} (h₁ : e₁ = e₁') (h₂ : e₂ = e₂') {u : e₁ ⟶ e₂}
    {u' : e₁' ⟶ e₂'} (hu : HEq u u') [p.IsHomLift (𝟙 σ.b) u] [p.IsHomLift (𝟙 σ.b) u'] :
    HEq (σ.vmap u) (σ.vmap u') := by
  subst h₁ h₂; cases hu; rfl

/-- Two sections with the same base, the same points and the same vertical action are equal. -/
lemma ext_of {σ τ : PiObj p q} (hb : σ.b = τ.b) (hs : ∀ e h h', σ.s e h = τ.s e h')
    (hv : ∀ {e e' : E} (u : e ⟶ e') (i : p.IsHomLift (𝟙 σ.b) u) (i' : p.IsHomLift (𝟙 τ.b) u),
      HEq (@PiObj.vmap _ _ _ _ _ _ _ _ σ e e' u i) (@PiObj.vmap _ _ _ _ _ _ _ _ τ e e' u i')) :
    σ = τ := by
  obtain ⟨b, s, l, v, vl, vi, vc⟩ := σ
  obtain ⟨b', s', l', v', vl', vi', vc'⟩ := τ
  obtain rfl : b = b' := hb
  obtain rfl : s = s' := funext fun e => funext fun h => hs e h h
  obtain rfl : @v = @v' := by
    funext e e' u i
    exact eq_of_heq (hv u i i)
  rfl

end PiObj

lemma PiHom.heq_of {σ τ τ' : PiObj p q} (hτ : τ = τ') {f : PiHom σ τ} {g : PiHom σ τ'}
    (hβ : HEq f.β g.β)
    (hθ : ∀ {e e' : E} (φ : e ⟶ e') (i : p.IsHomLift f.β φ) (i' : p.IsHomLift g.β φ),
      HEq (@PiHom.θ _ _ _ _ _ _ _ _ _ _ f e e' φ i) (@PiHom.θ _ _ _ _ _ _ _ _ _ _ g e e' φ i')) :
    HEq f g := by
  subst hτ
  obtain ⟨β, θ, l, nL, nR⟩ := f
  obtain ⟨β', θ', l', nL', nR'⟩ := g
  obtain rfl : β = β' := eq_of_heq hβ
  obtain rfl : @θ = @θ' := by
    funext e e' φ i
    exact eq_of_heq (hθ φ i i)
  rfl

namespace PiObj

variable (σ : PiObj p q)

section Normal

variable {e : E} (h : p.obj e = σ.b)

lemma cψ_one_y : (σ.cψ cp (𝟙 σ.b) h).y = e := cp.normal_y e _ h (by simp)

lemma cψ_one_κ : HEq (σ.cψ cp (𝟙 σ.b) h).κ (𝟙 e) := cp.normal_κ e _ h (by simp)

lemma cψ_one_eq : (σ.cψ cp (𝟙 σ.b) h).κ = eqToHom (σ.cψ_one_y cp h).symm :=
  eqToHom_of_heq _ _ (σ.cψ_one_κ cp h)

lemma cκ_one_y : (σ.cκ cp cq (𝟙 σ.b) h).y = σ.s e h :=
  (cq.normal_y _ _ ((σ.lies _ _).trans (σ.cψ_one_y cp h)) (by rw [σ.cψ_one_eq cp h]; simp)).trans
    (σ.s_congr (σ.cψ_one_y cp h) _ _)

lemma cκ_one_κ : HEq (σ.cκ cp cq (𝟙 σ.b) h).κ (𝟙 (σ.s _ (σ.cψ_src cp (𝟙 σ.b) h))) :=
  cq.normal_κ _ _ ((σ.lies _ _).trans (σ.cψ_one_y cp h)) (by rw [σ.cψ_one_eq cp h]; simp)

end Normal

/-- **Normality**: transport along an identity is the identity. -/
theorem transportC_id : σ.transportC cp cq (𝟙 σ.b) = σ := by
  refine ext_of rfl (fun e h h' => σ.cκ_one_y cp cq h) (fun {e₁ e₂} v i i' => ?_)
  have h₁ := IsHomLift.domain_eq p (𝟙 σ.b) v
  have h₂ := IsHomLift.codomain_eq p (𝟙 σ.b) v
  have := σ.cvert cp (𝟙 σ.b) v h₁ h₂
  refine (heq_inv_comp_comp_of_heq_id _ _ ?_ ?_ (σ.cκ_one_κ cp cq h₁)
      (σ.cκ_one_κ cp cq h₂) _).trans ?_
  · exact (σ.cκ_one_y cp cq h₁).trans (σ.s_congr (σ.cψ_one_y cp h₁) _ _).symm
  · exact (σ.cκ_one_y cp cq h₂).trans (σ.s_congr (σ.cψ_one_y cp h₂) _ _).symm
  exact σ.vmap_heq (σ.cψ_one_y cp h₁) (σ.cψ_one_y cp h₂)
    (heq_inv_comp_comp_of_heq_id _ _ (σ.cψ_one_y cp h₁) (σ.cψ_one_y cp h₂) (σ.cψ_one_κ cp h₁)
      (σ.cψ_one_κ cp h₂) v)

/-- **Normality**: the arrow to the transport along an identity is the identity. -/
theorem toTransportC_id : HEq (σ.toTransportC cp cq (𝟙 σ.b)) (PiHom.id σ) := by
  refine PiHom.heq_of (σ.transportC_id cp cq) HEq.rfl (fun {e e'} φ i i' => ?_)
  have h' := IsHomLift.codomain_eq p (𝟙 σ.b) φ
  have := σ.cvert' cp (𝟙 σ.b) φ h'
  refine (heq_comp_of_heq_id _ ?_ (σ.cκ_one_κ cp cq h') _).trans ?_
  · exact (σ.cκ_one_y cp cq h').trans (σ.s_congr (σ.cψ_one_y cp h') _ _).symm
  exact σ.vmap_heq rfl (σ.cψ_one_y cp h')
      (heq_comp_of_heq_id _ (σ.cψ_one_y cp h') (σ.cψ_one_κ cp h') φ)

end PiObj

end TransportC

/-! ## Restriction of the transport -/

section Res

variable {P : Type w} [Preorder P] {E B X : GDiag P} {p : E ⟶ B} {q : X ⟶ E} (sp : DSplit p)
  (sq : DSplit q) {y z : P} (hz : z ≤ y)
  (σy : PiObj (p.app (op y)) (q.app (op y))) (σz : PiObj (p.app (op z)) (q.app (op z)))
  (hbc : (B.res hz).obj σy.b = σz.b) {b'y : B.obj (op y)} (βy : σy.b ⟶ b'y) {b'z : B.obj (op z)}
  (βz : σz.b ⟶ b'z) (hb : (B.res hz).obj b'y = b'z) (hβ : HEq ((B.res hz).map βy) βz)

include hbc hβ in
/-- The restricted `p`-lift is the `p`-lift of the restriction. -/
lemma cψ_res (e : E.obj (op y)) (he : (p.app (op y)).obj e = b'y) :
    (E.res hz).obj (σy.cψ (sp.cl y) βy he).y =
        (σz.cψ (sp.cl z) βz ((fib_res p hz he).trans hb)).y ∧
      HEq ((E.res hz).map (σy.cψ (sp.cl y) βy he).κ)
        (σz.cψ (sp.cl z) βz ((fib_res p hz he).trans hb)).κ := by
  have H : HEq (inv βz) ((B.res hz).map (inv βy)) :=
    (heq_inv hbc hb hβ).symm.trans (heq_of_eq (Functor.map_inv (B.res hz) βy).symm)
  exact sp.res' hz e (eqToHom he ≫ inv βy) _ rfl hbc _
    ((eqToHom_comp_heq _ _).trans (H.trans (heq_map_eqToHom_comp (B.res hz) _ _).symm))

include hbc hβ in
/-- The restricted `q`-lift is the `q`-lift of the restriction. -/
lemma cκ_res (hsc : ∀ (e : E.obj (op y)) he he', (X.res hz).obj (σy.s e he) =
      σz.s ((E.res hz).obj e) he')
    (e : E.obj (op y)) (he : (p.app (op y)).obj e = b'y) :
    (X.res hz).obj (σy.cκ (sp.cl y) (sq.cl y) βy he).y =
        (σz.cκ (sp.cl z) (sq.cl z) βz ((fib_res p hz he).trans hb)).y ∧
      HEq ((X.res hz).map (σy.cκ (sp.cl y) (sq.cl y) βy he).κ)
        (σz.cκ (sp.cl z) (sq.cl z) βz ((fib_res p hz he).trans hb)).κ := by
  have k := cψ_res sp hz σy σz hbc βy βz hb hβ e he
  have H : HEq (inv (σz.cψ (sp.cl z) βz ((fib_res p hz he).trans hb)).κ)
      ((E.res hz).map (inv (σy.cψ (sp.cl y) βy he).κ)) :=
    (heq_inv rfl k.1 k.2).symm.trans (heq_of_eq (Functor.map_inv (E.res hz) _).symm)
  exact sq.res' hz _ (eqToHom (σy.lies _ _) ≫ inv (σy.cψ (sp.cl y) βy he).κ) _
    ((hsc _ _ ((fib_res p hz (σy.cψ_src (sp.cl y) βy he)).trans hbc)).trans (σz.s_congr k.1 _ _))
    rfl _
    ((eqToHom_comp_heq _ _).trans (H.trans (heq_map_eqToHom_comp (E.res hz) _ _).symm))

variable (hsc : ∀ (e : E.obj (op y)) he he',
    (X.res hz).obj (σy.s e he) = σz.s ((E.res hz).obj e) he')
  (hvc : ∀ {e e' : E.obj (op y)} (u : e ⟶ e') (hu : (p.app (op y)).IsHomLift (𝟙 σy.b) u)
    (hu' : (p.app (op z)).IsHomLift (𝟙 σz.b) ((E.res hz).map u)),
    HEq ((X.res hz).map (σy.vm u hu)) (σz.vm ((E.res hz).map u) hu'))

include hbc hb hβ hsc hvc in
/-- **The transport commutes with restriction**, on vertical arrows. -/
lemma transportC_vc {e₁ e₂ : E.obj (op y)} (u : e₁ ⟶ e₂)
    (hu : (p.app (op y)).IsHomLift (𝟙 b'y) u)
    (hu' : (p.app (op z)).IsHomLift (𝟙 b'z) ((E.res hz).map u)) :
    HEq ((X.res hz).map ((σy.transportC (sp.cl y) (sq.cl y) βy).vm u hu))
      ((σz.transportC (sp.cl z) (sq.cl z) βz).vm ((E.res hz).map u) hu') := by
  have := hu
  have := hu'
  have h₁ := IsHomLift.domain_eq (p.app (op y)) (𝟙 b'y) u
  have h₂ := IsHomLift.codomain_eq (p.app (op y)) (𝟙 b'y) u
  have kψ₁ := cψ_res sp hz σy σz hbc βy βz hb hβ e₁ h₁
  have kψ₂ := cψ_res sp hz σy σz hbc βy βz hb hβ e₂ h₂
  have kκ₁ := cκ_res sp sq hz σy σz hbc βy βz hb hβ hsc e₁ h₁
  have kκ₂ := cκ_res sp sq hz σy σz hbc βy βz hb hβ hsc e₂ h₂
  have hW := σy.cvert (sp.cl y) βy u h₁ h₂
  have hW' := vert_res p hz hbc _ hW
  have eq₁ := (hsc _ (σy.cψ_src (sp.cl y) βy h₁)
      ((fib_res p hz (σy.cψ_src (sp.cl y) βy h₁)).trans hbc)).trans
    (σz.s_congr kψ₁.1 _ (σz.cψ_src (sp.cl z) βz ((fib_res p hz h₁).trans hb)))
  have eq₂ := (hsc _ (σy.cψ_src (sp.cl y) βy h₂)
      ((fib_res p hz (σy.cψ_src (sp.cl y) βy h₂)).trans hbc)).trans
    (σz.s_congr kψ₂.1 _ (σz.cψ_src (sp.cl z) βz ((fib_res p hz h₂).trans hb)))
  have HW : HEq ((E.res hz).map (inv (σy.cψ (sp.cl y) βy h₁).κ ≫ u ≫ (σy.cψ (sp.cl y) βy h₂).κ))
      (inv (σz.cψ (sp.cl z) βz ((fib_res p hz h₁).trans hb)).κ ≫ (E.res hz).map u ≫
        (σz.cψ (sp.cl z) βz ((fib_res p hz h₂).trans hb)).κ) :=
    (heq_of_eq (map_inv_comp_comp (E.res hz) _ _ _)).trans
      (heq_comp kψ₁.1 rfl kψ₂.1 (heq_inv rfl kψ₁.1 kψ₁.2) (heq_comp rfl rfl kψ₂.1 HEq.rfl kψ₂.2))
  have := σz.cvert (sp.cl z) βz ((E.res hz).map u) ((fib_res p hz h₁).trans hb)
    ((fib_res p hz h₂).trans hb)
  have Hv := (hvc _ hW hW').trans (σz.vmap_heq kψ₁.1 kψ₂.1 HW)
  refine (heq_of_eq (map_inv_comp_comp (X.res hz) _ _ _)).trans ?_
  exact heq_comp kκ₁.1 eq₁ kκ₂.1 (heq_inv eq₁ kκ₁.1 kκ₁.2) (heq_comp eq₁ eq₂ kκ₂.1 Hv kκ₂.2)

include hbc hb hβ hsc hvc in
/-- **The arrow to the transport commutes with restriction.** -/
lemma toTransportC_θc {e e' : E.obj (op y)} (φ : e ⟶ e') (hφ : (p.app (op y)).IsHomLift βy φ)
    (hφ' : (p.app (op z)).IsHomLift βz ((E.res hz).map φ)) :
    HEq ((X.res hz).map ((σy.toTransportC (sp.cl y) (sq.cl y) βy).th φ hφ))
      ((σz.toTransportC (sp.cl z) (sq.cl z) βz).th ((E.res hz).map φ) hφ') := by
  have := hφ
  have := hφ'
  have h₀ := IsHomLift.domain_eq (p.app (op y)) βy φ
  have h' := IsHomLift.codomain_eq (p.app (op y)) βy φ
  have kψ := cψ_res sp hz σy σz hbc βy βz hb hβ e' h'
  have kκ := cκ_res sp sq hz σy σz hbc βy βz hb hβ hsc e' h'
  have hW := σy.cvert' (sp.cl y) βy φ h'
  have hW' := vert_res p hz hbc _ hW
  have eq₀ := hsc e h₀ ((fib_res p hz h₀).trans hbc)
  have eq₁ := (hsc _ (σy.cψ_src (sp.cl y) βy h')
      ((fib_res p hz (σy.cψ_src (sp.cl y) βy h')).trans hbc)).trans
    (σz.s_congr kψ.1 _ (σz.cψ_src (sp.cl z) βz ((fib_res p hz h').trans hb)))
  have HW : HEq ((E.res hz).map (φ ≫ (σy.cψ (sp.cl y) βy h').κ))
      ((E.res hz).map φ ≫ (σz.cψ (sp.cl z) βz ((fib_res p hz h').trans hb)).κ) :=
    (heq_of_eq ((E.res hz).map_comp _ _)).trans (heq_comp rfl rfl kψ.1 HEq.rfl kψ.2)
  have := σz.cvert' (sp.cl z) βz ((E.res hz).map φ) ((fib_res p hz h').trans hb)
  have Hv := (hvc _ hW hW').trans (σz.vmap_heq rfl kψ.1 HW)
  refine (heq_of_eq ((X.res hz).map_comp _ _)).trans ?_
  exact heq_comp eq₀ eq₁ kκ.1 Hv kκ.2

end Res

/-! ## `Π` of split types over the network -/

section Net

variable {P : Type w} [Preorder P]

lemma PiObj.transportC_congr {E B X : Type w} [Groupoid.{w} E] [Groupoid.{w} B] [Groupoid.{w} X]
    {p : E ⥤ B} {q : X ⥤ E} (cp : Cleavage p) (cq : Cleavage q) (σ : PiObj p q) {b₁ b₂ : B}
    (β₁ : σ.b ⟶ b₁) (β₂ : σ.b ⟶ b₂) (hb : b₁ = b₂) (h : HEq β₁ β₂) :
    σ.transportC cp cq β₁ = σ.transportC cp cq β₂ ∧
      HEq (σ.toTransportC cp cq β₁) (σ.toTransportC cp cq β₂) := by
  subst hb; cases h; exact ⟨rfl, HEq.rfl⟩

lemma res_res_heq (B : GDiag P) {x y z : P} (hy : y ≤ x) (hz : z ≤ y) {b b' : B.obj (op x)}
    (β : b ⟶ b') : HEq ((B.res hz).map ((B.res hy).map β)) ((B.res (hz.trans hy)).map β) :=
  (conj_eqToHom_iff_heq _ _ _ (Functor.congr_obj (B.res_comp hy hz) b')).1
    (Functor.congr_hom (B.res_comp hy hz) β)

variable {E B X : GDiag P} {p : E ⟶ B} {q : X ⟶ E} [∀ y : Pᵒᵖ, (p.app y).IsPreFibered]
  (sp : DSplit p) (sq : DSplit q)

/-- The arrow `β`, restricted to the level `y`. -/
noncomputable def dβ {x : P} (σ : DPiObj p q x) {b' : B.obj (op x)} (β : (σ.σ x le_rfl).b ⟶ b')
    (y : P) (hy : y ≤ x) : (σ.σ y hy).b ⟶ (B.res hy).obj b' :=
  eqToHom (σ.bc x y le_rfl hy).symm ≫ (B.res hy).map β

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
lemma dβ_res {x : P} (σ : DPiObj p q x) {b' : B.obj (op x)} (β : (σ.σ x le_rfl).b ⟶ b') {y z : P}
    (hy : y ≤ x) (hz : z ≤ y) :
    HEq ((B.res hz).map (dβ σ β y hy)) (dβ σ β z (hz.trans hy)) :=
  (heq_map_eqToHom_comp (B.res hz) _ _).trans
    ((res_res_heq B hy hz β).trans (eqToHom_comp_heq _ _).symm)

/-- The transported family. -/
noncomputable def dLiftObj {x : P} (σ : DPiObj p q x) {b' : B.obj (op x)}
    (β : (σ.σ x le_rfl).b ⟶ b') : DPiObj p q x where
  σ y hy := (σ.σ y hy).transportC (sp.cl y) (sq.cl y) (dβ σ β y hy)
  bc _ _ hy hz := Functor.congr_obj (B.res_comp hy hz) b'
  sc y z hy hz e he := (cκ_res sp sq hz (σ.σ y hy) (σ.σ z (hz.trans hy)) (σ.bc y z hy hz)
    (dβ σ β y hy) (dβ σ β z (hz.trans hy)) (Functor.congr_obj (B.res_comp hy hz) b')
    (dβ_res σ β hy hz) (fun e he _ => σ.sc y z hy hz e he) e he).1
  vc y z hy hz _ _ u hu := transportC_vc sp sq hz (σ.σ y hy) (σ.σ z (hz.trans hy))
    (σ.bc y z hy hz) (dβ σ β y hy) (dβ σ β z (hz.trans hy))
    (Functor.congr_obj (B.res_comp hy hz) b') (dβ_res σ β hy hz)
    (fun e he _ => σ.sc y z hy hz e he) (fun u hu _ => σ.vc y z hy hz u hu) u hu _

/-- The arrow from a family to its transport. -/
noncomputable def dLiftHom {x : P} (σ : DPiObj p q x) {b' : B.obj (op x)}
    (β : (σ.σ x le_rfl).b ⟶ b') : σ ⟶ dLiftObj sp sq σ β where
  θ y hy := (σ.σ y hy).toTransportC (sp.cl y) (sq.cl y) (dβ σ β y hy)
  βc _ _ hy hz := dβ_res σ β hy hz
  θc y z hy hz _ _ φ hφ := toTransportC_θc sp sq hz (σ.σ y hy) (σ.σ z (hz.trans hy))
    (σ.bc y z hy hz) (dβ σ β y hy) (dβ σ β z (hz.trans hy))
    (Functor.congr_obj (B.res_comp hy hz) b') (dβ_res σ β hy hz)
    (fun e he _ => σ.sc y z hy hz e he) (fun u hu _ => σ.vc y z hy hz u hu) φ hφ _

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
/-- Along an identity, the restricted arrows are identities. -/
lemma dβ_id_heq {x : P} (σ : DPiObj p q x) (y : P) (hy : y ≤ x) :
    HEq (dβ σ (𝟙 (σ.σ x le_rfl).b) y hy) (𝟙 (σ.σ y hy).b) :=
  (eqToHom_comp_heq _ _).trans ((heq_of_eq ((B.res hy).map_id _)).trans
    (heq_id_of_eq (σ.bc x y le_rfl hy)))

omit [∀ y : Pᵒᵖ, (p.app y).IsPreFibered] in
lemma dLiftObj_id {x : P} (σ : DPiObj p q x) : dLiftObj sp sq σ (𝟙 (σ.σ x le_rfl).b) = σ :=
  DPiObj.ext' (funext fun y => funext fun hy =>
    ((σ.σ y hy).transportC_congr (sp.cl y) (sq.cl y) _ _ (σ.bc x y le_rfl hy)
      (dβ_id_heq σ y hy)).1.trans ((σ.σ y hy).transportC_id (sp.cl y) (sq.cl y)))

lemma dLiftHom_id {x : P} (σ : DPiObj p q x) : HEq (dLiftHom sp sq σ (𝟙 (σ.σ x le_rfl).b)) (𝟙 σ) :=
  DPiHom.heq_of rfl (dLiftObj_id sp sq σ) fun y hy =>
    ((σ.σ y hy).transportC_congr (sp.cl y) (sq.cl y) _ _ (σ.bc x y le_rfl hy)
      (dβ_id_heq σ y hy)).2.trans ((σ.σ y hy).toTransportC_id (sp.cl y) (sq.cl y))

/-- The transport is a lift of `β` along the projection `Π_p q ⟶ B`. -/
lemma dLift_isHomLift {x : P} (σ : DPiObj p q x) {b' : B.obj (op x)}
    (β : (σ.σ x le_rfl).b ⟶ b') :
    ((dpiProj p q).app (op x)).IsHomLift β (dLiftHom sp sq σ β) := by
  refine IsHomLift.of_fac' _ _ _ rfl (Functor.congr_obj (B.res_refl x) b') ?_
  change dβ σ β x le_rfl = _
  have h := Functor.congr_hom (B.res_refl x) β
  rw [dβ, h]
  simp only [Functor.id_map, eqToHom_trans_assoc]
  rfl

/-- **The normal cleavage of `Π_p q ⟶ B`** at a level, by transport of families of sections. -/
noncomputable def dpiCleavage (x : P) : Cleavage ((dpiProj p q).app (op x)) where
  lift σ _ β := ⟨dLiftObj sp sq σ β, dLiftHom sp sq σ β, dLift_isHomLift sp sq σ β⟩
  normal_y σ _ β he hβ := by
    subst hβ he
    exact dLiftObj_id sp sq σ
  normal_κ σ _ β he hβ := by
    subst hβ he
    exact dLiftHom_id sp sq σ

/-- The transport, restricted, is the transport of the restriction. -/
lemma dLift_res {x x' : P} (hle : x' ≤ x) (σ : DPiObj p q x) {b' : B.obj (op x)}
    (β : (σ.σ x le_rfl).b ⟶ b') {b'' : B.obj (op x')}
    (β' : (σ.σ x' (le_rfl.trans hle)).b ⟶ b'') (hb : (B.res hle).obj b' = b'')
    (hβ : HEq β' ((B.res hle).map β)) (y : P) (hy : y ≤ x') :
    (σ.σ y (hy.trans hle)).transportC (sp.cl y) (sq.cl y) (dβ σ β y (hy.trans hle)) =
        (σ.σ y (hy.trans hle)).transportC (sp.cl y) (sq.cl y)
          (dβ ((dpiRes hle).obj σ) β' y hy) ∧
      HEq ((σ.σ y (hy.trans hle)).toTransportC (sp.cl y) (sq.cl y) (dβ σ β y (hy.trans hle)))
        ((σ.σ y (hy.trans hle)).toTransportC (sp.cl y) (sq.cl y)
          (dβ ((dpiRes hle).obj σ) β' y hy)) :=
  (σ.σ y (hy.trans hle)).transportC_congr (sp.cl y) (sq.cl y) _ _
    ((Functor.congr_obj (B.res_comp hle hy) b').symm.trans (congrArg (B.res hy).obj hb))
    ((eqToHom_comp_heq _ _).trans (((res_res_heq B hle hy β).symm.trans
      (heq_map' (B.res hy) (σ.bc x x' le_rfl hle) hb hβ.symm)).trans (eqToHom_comp_heq _ _).symm))

/-- **`Π` of split types is split**: the transport cleavages of `Π_p q ⟶ B` commute with the
restrictions. -/
noncomputable def dpiSplit : DSplit (dpiProj p q) where
  cl x := dpiCleavage sp sq x
  res_y h σ _ β := DPiObj.ext' (funext fun y => funext fun hy =>
    (dLift_res sp sq h σ β _ rfl (eqToHom_comp_heq _ _) y hy).1)
  res_κ h σ _ β := DPiHom.heq_of rfl
    (DPiObj.ext' (funext fun y => funext fun hy =>
      (dLift_res sp sq h σ β _ rfl (eqToHom_comp_heq _ _) y hy).1))
    (fun y hy => (dLift_res sp sq h σ β _ rfl (eqToHom_comp_heq _ _) y hy).2)

/-- **`Π` preserves types over the network** (for split types). -/
theorem dpiProj_isDType (sp : DSplit p) (sq : DSplit q) : IsDType (dpiProj p q) :=
  (dpiSplit sp sq).isDType

end Net

end GroupoidModel
