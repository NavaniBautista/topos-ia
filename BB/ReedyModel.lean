/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin §2.4, Theorem 2.2 and its Corollary for an arbitrary model category `M`

`P` is a finite poset (the poset of a DNN), `M` a category, and `F : Pᵒᵖ ⥤ M` a presheaf. In the
injective (left) Lurie structure the trivial cofibrations of `M^P` are the levelwise trivial
cofibrations, so `F` is **fibrant** iff every map `H ⟶ F` extends along every levelwise trivial
cofibration `H ⟶ H'` (`Fibrant`). This works for any class `J` of maps of `M` containing identities.

* `reedy` (the Reedy characterization of fibrant objects for an inverse category, Hovey Thm 5.1.3):
  `F` is fibrant iff, at every vertex `x`, the matching map `F(x) → lim_{y<x} F(y)` has the right
  lifting property against `J`. This is first stated in cone form (`MatchingLift`), then with the
  matching object as a limit (`matchingLift_iff_rlp`).
* `thm_2_2_cor` (**Corollary of Thm 2.2**, p. 40) for a model category `M` (Mathlib's
  `ModelCategory`) and a tree-like poset: `F` is fibrant iff every map `F(x) → ∏_{c} F(c)` to the
  layers just below is a fibration of `M`. At a minimal vertex the product is terminal, so this is
  "`F(x)` fibrant". With one lower neighbour it is a fibration along the arrow, and at a confluence
  a *multi-fibration* (the paper's term, p. 40).

The paper's proof (p. 40) is the (⇐) direction: induction on vertices, lifting at a maximal vertex
against the matching map. (⇒) is the "conversely" step. Its general form needs test presheaves on
three levels (`tri`): the boundary of a representable with `A` at `x` and `B` below `x`.
`Reedy.lean` is the case `M = Set`.
-/

open CategoryTheory Limits Opposite

namespace ReedyModel

universe v u

variable {P : Type} [PartialOrder P] {M : Type u} [Category.{v} M]

/-- Restriction along `y ≤ x`. -/
abbrev res (F : Pᵒᵖ ⥤ M) {x y : P} (h : y ≤ x) : F.obj (op x) ⟶ F.obj (op y) :=
  F.map (homOfLE h).op

lemma res_res (F : Pᵒᵖ ⥤ M) {x y z : P} (h₁ : y ≤ x) (h₂ : z ≤ y) :
    res F h₁ ≫ res F h₂ = res F (h₂.trans h₁) := by
  rw [← F.map_comp]; rfl

lemma res_refl (F : Pᵒᵖ ⥤ M) (x : P) : res F (le_refl x) = 𝟙 _ := by
  rw [← F.map_id]; rfl

lemma res_nat {F G : Pᵒᵖ ⥤ M} (α : F ⟶ G) {x y : P} (h : y ≤ x) :
    res F h ≫ α.app (op y) = α.app (op x) ≫ res G h := α.naturality _

/-- Fibrant objects for the class `J`: extension along levelwise-`J` maps. -/
def Fibrant (J : MorphismProperty M) (F : Pᵒᵖ ⥤ M) : Prop :=
  ∀ ⦃H H' : Pᵒᵖ ⥤ M⦄ (η : H ⟶ H'), (∀ z, J (η.app z)) → ∀ u : H ⟶ F, ∃ u' : H' ⟶ F, η ≫ u' = u

/-- A compatible family `B → F(y)`, `y < x`: a cone over the matching diagram. -/
def Compat (F : Pᵒᵖ ⥤ M) (x : P) {B : M} (b : ∀ y, y < x → (B ⟶ F.obj (op y))) : Prop :=
  ∀ y z (hy : y < x) (hz : z < x) (h : z ≤ y), b y hy ≫ res F h = b z hz

/-- The matching map at `x` has the right lifting property against `J` (cone form). -/
def MatchingLift (J : MorphismProperty M) (F : Pᵒᵖ ⥤ M) (x : P) : Prop :=
  ∀ ⦃A B : M⦄ (j : A ⟶ B), J j → ∀ (a : A ⟶ F.obj (op x)) (b : ∀ y, y < x → (B ⟶ F.obj (op y))),
    Compat F x b → (∀ y hy, j ≫ b y hy = a ≫ res F hy.le) →
    ∃ l : B ⟶ F.obj (op x), j ≫ l = a ∧ ∀ y hy, l ≫ res F hy.le = b y hy

/-! ## (⇐): extension by induction on down-closed sets (the paper's proof, p. 40) -/

section Extension

variable {J : MorphismProperty M} {F H H' : Pᵒᵖ ⥤ M} (η : H ⟶ H') (u : H ⟶ F)

/-- A partial extension of `u` along `η` on a down-closed set `D`. -/
def PartialExt (D : Finset P) : Prop :=
  ∃ v : ∀ x, x ∈ D → (H'.obj (op x) ⟶ F.obj (op x)),
    (∀ x hx, η.app (op x) ≫ v x hx = u.app (op x)) ∧
    ∀ x y (hx : x ∈ D) (hy : y ∈ D) (h : y ≤ x), v x hx ≫ res F h = res H' h ≫ v y hy

include η u in
theorem partialExt (hJ : ∀ z, J (η.app z)) (hm : ∀ x, MatchingLift J F x)
    (n : ℕ) : ∀ D : Finset P, D.card = n → (∀ ⦃x y⦄, y ≤ x → x ∈ D → y ∈ D) →
      PartialExt η u D := by
  classical
  induction n with
  | zero =>
    intro D hD _
    obtain rfl := Finset.card_eq_zero.1 hD
    exact ⟨fun x hx => absurd hx (Finset.notMem_empty x),
      fun x hx => absurd hx (Finset.notMem_empty x),
      fun x _ hx => absurd hx (Finset.notMem_empty x)⟩
  | succ n ih =>
    intro D hD hdown
    obtain ⟨m, hm', hmax⟩ := D.exists_maximal (Finset.card_pos.1 (by omega))
    have hdown' : ∀ ⦃x y⦄, y ≤ x → x ∈ D.erase m → y ∈ D.erase m := fun x y h hx => by
      refine Finset.mem_erase.2 ⟨fun hym => ?_, hdown h (Finset.mem_of_mem_erase hx)⟩
      subst hym
      exact (Finset.mem_erase.1 hx).1 (le_antisymm (hmax (Finset.mem_of_mem_erase hx) h) h)
    obtain ⟨v, hvext, hvnat⟩ := ih _ (by rw [Finset.card_erase_of_mem hm']; omega) hdown'
    have hlow : ∀ y, y < m → y ∈ D.erase m := fun y hy =>
      Finset.mem_erase.2 ⟨hy.ne, hdown hy.le hm'⟩
    -- the lifting square at the maximal vertex `m`
    obtain ⟨l, hl₁, hl₂⟩ := hm m (η.app (op m)) (hJ _) (u.app (op m))
      (fun y hy => res H' hy.le ≫ v y (hlow y hy))
      (fun y z hy hz h => by
        rw [Category.assoc, hvnat y z _ _ h, ← Category.assoc, res_res])
      (fun y hy => by
        rw [← Category.assoc, ← res_nat, Category.assoc, hvext, res_nat])
    refine ⟨fun x hx => if h : x = m then h ▸ l else v x (Finset.mem_erase.2 ⟨h, hx⟩), ?_, ?_⟩
    · intro x hx
      by_cases h : x = m
      · subst h; dsimp only; rw [dif_pos rfl]; exact hl₁
      · simp only [dif_neg h, hvext]
    · intro x y hx hy hyx
      by_cases hxm : x = m
      · subst hxm
        by_cases hym : y = x
        · subst hym; dsimp only
          rw [dif_pos rfl, res_refl F, res_refl H', Category.id_comp, Category.comp_id]
        · dsimp only
          rw [dif_pos rfl, dif_neg hym]
          exact hl₂ y (lt_of_le_of_ne hyx hym)
      · have hym : y ≠ m := fun hym => hxm (le_antisymm (hmax hx (hym ▸ hyx)) (hym ▸ hyx))
        dsimp only
        rw [dif_neg hxm, dif_neg hym]
        exact hvnat x y _ _ hyx

end Extension

/-! ## (⇒): three-level test presheaves -/

/-- Position of `z` relative to `x`: outside `↓x`, at `x`, or strictly below. -/
inductive Pos | out | here | below

/-- Restriction goes from `out` to anything, from `here` to `here`/`below`, `below` to `below`. -/
def Pos.Le : Pos → Pos → Prop
  | .out, _ => True
  | .here, .here => True
  | .here, .below => True
  | .below, .below => True
  | _, _ => False

open Classical in
/-- The position of `z` relative to `x`. -/
noncomputable def pos (x z : P) : Pos := if z < x then .below else if z = x then .here else .out

lemma pos_below {x z : P} (h : pos x z = .below) : z < x := by
  unfold pos at h; split_ifs at h with h₁; exact h₁

lemma pos_here {x z : P} (h : pos x z = .here) : z = x := by
  unfold pos at h; split_ifs at h with h₁ h₂; exact h₂

lemma pos_self (x : P) : pos x x = .here := by simp [pos]

lemma pos_of_lt {x z : P} (h : z < x) : pos x z = .below := by simp [pos, h]

lemma pos_anti (x : P) {z w : P} (h : w ≤ z) : Pos.Le (pos x z) (pos x w) := by
  unfold pos
  by_cases hz : z < x
  · simp [hz, h.trans_lt hz, Pos.Le]
  by_cases hz' : z = x
  · subst hz'
    by_cases hw : w < z
    · simp [hw, Pos.Le]
    · obtain rfl : w = z := (eq_or_lt_of_le h).resolve_right hw
      simp [Pos.Le]
  · simp only [hz, hz', if_false]
    split_ifs <;> trivial

section Test

variable [HasInitial M]

/-- The three-level object: `⊥` outside `↓x`, `A` at `x`, `B` strictly below. -/
noncomputable def obj3 (A B : M) : Pos → M
  | .out => ⊥_ M
  | .here => A
  | .below => B

/-- The structure maps of the three-level object. -/
noncomputable def map3 {A B : M} (g : A ⟶ B) : ∀ p q, Pos.Le p q → (obj3 A B p ⟶ obj3 A B q)
  | .out, _, _ => initial.to _
  | .here, .here, _ => 𝟙 A
  | .here, .below, _ => g
  | .below, .below, _ => 𝟙 B
  | .here, .out, h => False.elim h
  | .below, .out, h => False.elim h
  | .below, .here, h => False.elim h

lemma map3_id {A B : M} (g : A ⟶ B) (p : Pos) (h) : map3 g p p h = 𝟙 _ := by
  cases p
  · exact initial.hom_ext _ _
  · rfl
  · rfl

lemma map3_comp {A B : M} (g : A ⟶ B) (p q r : Pos) (h₁ h₂ h₃) :
    map3 g p r h₃ = map3 g p q h₁ ≫ map3 g q r h₂ := by
  cases p <;> cases q <;> cases r <;>
    first
    | exact initial.hom_ext _ _
    | exact False.elim h₁ | exact False.elim h₂ | exact False.elim h₃
    | exact (Category.id_comp _).symm | exact (Category.comp_id _).symm

/-- The three-level presheaf `tri x g`: `⊥` off `↓x`, `A` at `x`, `B` below, with `g : A → B`. -/
noncomputable def tri (x : P) {A B : M} (g : A ⟶ B) : Pᵒᵖ ⥤ M where
  obj z := obj3 A B (pos x z.unop)
  map f := map3 g _ _ (pos_anti x (leOfHom f.unop))
  map_id _ := map3_id g _ _
  map_comp _ _ := map3_comp g _ _ _ _ _ _

/-- Maps of three-level objects. -/
noncomputable def hom3 {A B A' B' : M} (fA : A ⟶ A') (fB : B ⟶ B') : ∀ p, obj3 A B p ⟶ obj3 A' B' p
  | .out => 𝟙 _
  | .here => fA
  | .below => fB

lemma hom3_nat {A B A' B' : M} {g : A ⟶ B} {g' : A' ⟶ B'} (fA : A ⟶ A') (fB : B ⟶ B')
    (w : g ≫ fB = fA ≫ g') : ∀ p q (h : Pos.Le p q),
      map3 g p q h ≫ hom3 fA fB q = hom3 fA fB p ≫ map3 g' p q h
  | .out, _, _ => initial.hom_ext _ _
  | .here, .here, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | .here, .below, _ => w
  | .below, .below, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | .here, .out, h => False.elim h
  | .below, .out, h => False.elim h
  | .below, .here, h => False.elim h

/-- Maps of three-level presheaves, given a commutative square. -/
noncomputable def triHom (x : P) {A B A' B' : M} {g : A ⟶ B} {g' : A' ⟶ B'} (fA : A ⟶ A')
    (fB : B ⟶ B') (w : g ≫ fB = fA ≫ g') : tri x g ⟶ tri x g' where
  app z := hom3 fA fB (pos x z.unop)
  naturality _ _ f := hom3_nat fA fB w _ _ (pos_anti x (leOfHom f.unop))

section Forward

variable {F : Pᵒᵖ ⥤ M} {x : P} {A B : M} (j : A ⟶ B) (a : A ⟶ F.obj (op x))
  (b : ∀ y, y < x → (B ⟶ F.obj (op y)))

/-- Components of the test map `tri x j ⟶ F`. -/
noncomputable def uapp (z : P) : ∀ p, pos x z = p → (obj3 A B p ⟶ F.obj (op z))
  | .out, _ => initial.to _
  | .here, h => a ≫ res F (le_of_eq (pos_here h))
  | .below, h => b z (pos_below h)

variable {j a b}

lemma uapp_nat (hb : Compat F x b) (hsq : ∀ y hy, j ≫ b y hy = a ≫ res F hy.le) {z w : P}
    (hwz : w ≤ z) : ∀ p q (hp : pos x z = p) (hq : pos x w = q) (hpq : Pos.Le p q),
      map3 j p q hpq ≫ uapp a b w q hq = uapp a b z p hp ≫ res F hwz
  | .out, _, _, _, _ => initial.hom_ext _ _
  | .here, .here, hp, hq, _ => by
      change 𝟙 A ≫ (a ≫ res F _) = (a ≫ res F _) ≫ res F hwz
      rw [Category.id_comp, Category.assoc, res_res]
  | .here, .below, hp, hq, _ => by
      change j ≫ b w _ = (a ≫ res F _) ≫ res F hwz
      rw [Category.assoc, res_res]; exact hsq _ _
  | .below, .below, hp, hq, _ => by
      change 𝟙 B ≫ b w _ = b z _ ≫ res F hwz
      rw [Category.id_comp]; exact (hb _ _ _ _ _).symm
  | .here, .out, _, _, h => False.elim h
  | .below, .out, _, _, h => False.elim h
  | .below, .here, _, _, h => False.elim h

/-- The test map `tri x j ⟶ F` built from the lifting square. -/
noncomputable def testMap (hb : Compat F x b) (hsq : ∀ y hy, j ≫ b y hy = a ≫ res F hy.le) :
    tri x j ⟶ F where
  app z := uapp a b z.unop _ rfl
  naturality _ _ f := uapp_nat hb hsq (leOfHom f.unop) _ _ rfl rfl _

lemma fwd_here : ∀ (p : Pos) (hp : pos x x = p) (e : B = obj3 B B p)
    (φ : obj3 B B p ⟶ F.obj (op x)),
    hom3 j (𝟙 B) p ≫ φ = uapp a b x p hp → j ≫ eqToHom e ≫ φ = a := by
  intro p hp e φ h
  obtain rfl : p = .here := hp.symm.trans (pos_self x)
  have e1 : eqToHom e = 𝟙 B := rfl
  have h2 : eqToHom e ≫ φ = φ := by rw [e1]; exact Category.id_comp _
  rw [h2]
  exact h.trans ((congrArg (a ≫ ·) (res_refl F x)).trans (Category.comp_id a))

lemma fwd_below {y : P} (hy : y < x) : ∀ (p q : Pos) (_ : pos x x = p) (hq : pos x y = q)
    (hpq : Pos.Le p q) (e : B = obj3 B B p) (φx : obj3 B B p ⟶ F.obj (op x))
    (φy : obj3 B B q ⟶ F.obj (op y)), hom3 j (𝟙 B) q ≫ φy = uapp a b y q hq →
      map3 (𝟙 B) p q hpq ≫ φy = φx ≫ res F hy.le → (eqToHom e ≫ φx) ≫ res F hy.le = b y hy := by
  intro p q hp hq hpq e φx φy h₁ h₂
  obtain rfl : p = .here := hp.symm.trans (pos_self x)
  obtain rfl : q = .below := hq.symm.trans (pos_of_lt hy)
  have e1 : eqToHom e = 𝟙 B := rfl
  have h2 : eqToHom e ≫ φx = φx := by rw [e1]; exact Category.id_comp _
  exact (congrArg (· ≫ res F hy.le) h2).trans (h₂.symm.trans h₁)

end Forward

variable {J : MorphismProperty M}

lemma hom3_mem [J.ContainsIdentities] {A B : M} {j : A ⟶ B} (hj : J j) :
    ∀ p, J (hom3 (A' := B) (B' := B) j (𝟙 B) p)
  | .out => J.id_mem _
  | .here => hj
  | .below => J.id_mem _

theorem matchingLift_of_fibrant [J.ContainsIdentities] {F : Pᵒᵖ ⥤ M} (hF : Fibrant J F) (x : P) :
    MatchingLift J F x := by
  intro A B j hj a b hb hsq
  have w : j ≫ 𝟙 B = j ≫ 𝟙 B := rfl
  obtain ⟨u', hu'⟩ := hF (triHom x j (𝟙 B) w) (fun z => hom3_mem hj _) (testMap hb hsq)
  have e : B = obj3 B B (pos x x) := by rw [pos_self]; rfl
  refine ⟨eqToHom e ≫ u'.app (op x), ?_, fun y hy => ?_⟩
  · exact fwd_here _ rfl e _ (congrArg (fun φ => φ.app (op x)) hu')
  · exact fwd_below hy _ _ rfl rfl _ e _ _ (congrArg (fun φ => φ.app (op y)) hu')
      (u'.naturality (homOfLE hy.le).op)

end Test

variable {J : MorphismProperty M}

/-- **Reedy characterization** (cone form): on a finite poset, `F` is fibrant for the levelwise-`J`
maps iff every matching map lifts against `J`. -/
theorem reedy [Finite P] [HasInitial M] [J.ContainsIdentities] (F : Pᵒᵖ ⥤ M) :
    Fibrant J F ↔ ∀ x, MatchingLift J F x := by
  have := Fintype.ofFinite P
  classical
  refine ⟨matchingLift_of_fibrant, fun hm H H' η hJ u => ?_⟩
  obtain ⟨v, hvext, hvnat⟩ := partialExt η u hJ hm _ Finset.univ rfl
    (fun _ _ _ _ => Finset.mem_univ _)
  refine ⟨{ app := fun z => v z.unop (Finset.mem_univ _), naturality := fun z w f => ?_ }, ?_⟩
  · exact (hvnat z.unop w.unop _ _ (leOfHom f.unop)).symm
  · ext z; exact hvext z.unop _

/-! ## The matching object as a limit -/

/-- The vertices strictly below `x`. -/
abbrev Below (x : P) := {y : P // y < x}

/-- The matching diagram `(Below x)ᵒᵖ ⥤ M`. -/
abbrev matchDiag (F : Pᵒᵖ ⥤ M) (x : P) : (Below x)ᵒᵖ ⥤ M :=
  (Monotone.functor (f := (Subtype.val : Below x → P)) fun _ _ h => h).op ⋙ F

/-- The cone of `F(x)` over the matching diagram. -/
def matchCone (F : Pᵒᵖ ⥤ M) (x : P) : Cone (matchDiag F x) where
  pt := F.obj (op x)
  π := { app := fun y => res F y.unop.2.le
         naturality := fun y z f => by
           simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
           exact (res_res F _ _).symm }

/-- The matching map `F(x) ⟶ M_x F = lim_{y<x} F(y)`. -/
noncomputable def matchingMap (F : Pᵒᵖ ⥤ M) (x : P) [HasLimit (matchDiag F x)] :
    F.obj (op x) ⟶ limit (matchDiag F x) :=
  limit.lift _ (matchCone F x)

@[reassoc (attr := simp)]
lemma matchingMap_π (F : Pᵒᵖ ⥤ M) (x : P) [HasLimit (matchDiag F x)] (y : (Below x)ᵒᵖ) :
    matchingMap F x ≫ limit.π _ y = res F y.unop.2.le :=
  limit.lift_π _ _

/-- The cone of a compatible family over the matching diagram. -/
def famCone (F : Pᵒᵖ ⥤ M) (x : P) {B : M} (b : ∀ y, y < x → (B ⟶ F.obj (op y)))
    (hb : Compat F x b) : Cone (matchDiag F x) where
  pt := B
  π := { app := fun y => b y.unop.1 y.unop.2
         naturality := fun y z f => by
           exact (Category.id_comp _).trans (hb _ _ _ _ (leOfHom f.unop)).symm }

/-- The cone form is the right lifting property of the matching map. -/
theorem matchingLift_iff_rlp (F : Pᵒᵖ ⥤ M) (x : P) [HasLimit (matchDiag F x)] :
    MatchingLift J F x ↔ J.rlp (matchingMap F x) := by
  constructor
  · intro h A B j hj
    refine ⟨fun {a c} sq => ?_⟩
    let π : ∀ y, y < x → (limit (matchDiag F x) ⟶ F.obj (op y)) := fun y hy =>
      limit.π (matchDiag F x) (op (⟨y, hy⟩ : Below x))
    obtain ⟨l, hl₁, hl₂⟩ := h j hj a (fun y hy => c ≫ π y hy)
      (fun y z hy hz hzy => by
        rw [Category.assoc]
        exact congrArg (c ≫ ·) (limit.w (matchDiag F x)
          (homOfLE (show (⟨z, hz⟩ : Below x) ≤ ⟨y, hy⟩ from hzy)).op))
      (fun y hy => by
        rw [← Category.assoc, ← sq.w, Category.assoc]
        exact congrArg (a ≫ ·) (matchingMap_π F x (op ⟨y, hy⟩)))
    refine ⟨⟨⟨l, hl₁, limit.hom_ext fun y => ?_⟩⟩⟩
    rw [Category.assoc, matchingMap_π]
    exact hl₂ _ _
  · intro h A B j hj a b hb hsq
    let c : B ⟶ limit (matchDiag F x) := limit.lift (matchDiag F x) (famCone F x b hb)
    have sq : CommSq a j (matchingMap F x) c := ⟨limit.hom_ext fun y => by
      rw [Category.assoc, matchingMap_π, Category.assoc]
      exact (hsq _ _).symm.trans (congrArg (j ≫ ·) (limit.lift_π (famCone F x b hb) y).symm)⟩
    have := h j hj
    refine ⟨sq.lift, sq.fac_left, fun y hy => ?_⟩
    have e := sq.fac_right =≫ limit.π (matchDiag F x) (op (⟨y, hy⟩ : Below x))
    rw [Category.assoc, matchingMap_π] at e
    exact e.trans (limit.lift_π _ _)

/-! ## Tree-like posets: the matching object is a product (multi-fibrations) -/

/-- `x` is tree-like with lower covers `cov`: every `y < x` lies below exactly one `c ∈ cov`. -/
def TreeAt (x : P) (cov : Set P) : Prop := (∀ c ∈ cov, c < x) ∧ ∀ y, y < x → ∃! c, c ∈ cov ∧ y ≤ c

/-- Lifting against the map `F(x) → ∏_{c ∈ cov} F(c)` (cone form). -/
def MultiLift (J : MorphismProperty M) (F : Pᵒᵖ ⥤ M) (x : P) (cov : Set P)
    (hc : ∀ c ∈ cov, c < x) : Prop :=
  ∀ ⦃A B : M⦄ (j : A ⟶ B), J j → ∀ (a : A ⟶ F.obj (op x)) (b : ∀ c : cov, B ⟶ F.obj (op c.1)),
    (∀ c : cov, j ≫ b c = a ≫ res F (hc c c.2).le) →
    ∃ l : B ⟶ F.obj (op x), j ≫ l = a ∧ ∀ c : cov, l ≫ res F (hc c c.2).le = b c

lemma res_congr' (F : Pᵒᵖ ⥤ M) {B : M} {cov : Set P}
    (t : ∀ c : cov, B ⟶ F.obj (op c.1)) {c c' : cov}
    (h : c = c') {y : P} (h₁ : y ≤ c) (h₂ : y ≤ c') : t c ≫ res F h₁ = t c' ≫ res F h₂ := by
  subst h; rfl

theorem multiLift_iff (F : Pᵒᵖ ⥤ M) {x : P} {cov : Set P} (hx : TreeAt x cov) :
    MultiLift J F x cov hx.1 ↔ MatchingLift J F x := by
  have hc : ∀ y (hy : y < x), (hx.2 y hy).choose ∈ cov ∧ y ≤ (hx.2 y hy).choose :=
    fun y hy => (hx.2 y hy).choose_spec.1
  have hcc : ∀ c : cov, (hx.2 c (hx.1 c c.2)).choose = c := fun c =>
    ((hx.2 c (hx.1 c c.2)).unique (hc c (hx.1 c c.2)) ⟨c.2, le_rfl⟩)
  constructor
  · intro h A B j hj a b hb hsq
    obtain ⟨l, hl₁, hl₂⟩ := h j hj a (fun c => b c (hx.1 c c.2)) (fun c => hsq _ _)
    refine ⟨l, hl₁, fun y hy => ?_⟩
    have e := hl₂ ⟨_, (hc y hy).1⟩
    rw [← hb _ _ (hx.1 _ (hc y hy).1) hy (hc y hy).2, ← e, Category.assoc, res_res]
  · intro h A B j hj a t ht
    let b : ∀ y, y < x → (B ⟶ F.obj (op y)) := fun y hy => t ⟨_, (hc y hy).1⟩ ≫ res F (hc y hy).2
    have hb : Compat F x b := fun y z hy hz hzy => by
      have e : (hx.2 z hz).choose = (hx.2 y hy).choose :=
        (hx.2 z hz).unique (hc z hz) ⟨(hc y hy).1, hzy.trans (hc y hy).2⟩
      simp only [b, Category.assoc, res_res]
      exact res_congr' F t (Subtype.ext e.symm) _ _
    have hbc : ∀ c : cov, b c (hx.1 c c.2) = t c := fun c =>
      (res_congr' F t (c' := c) (Subtype.ext (hcc c)) _ le_rfl).trans (by rw [res_refl,
        Category.comp_id])
    obtain ⟨l, hl₁, hl₂⟩ := h j hj a b hb (fun y hy => by
      change j ≫ (t _ ≫ res F _) = _
      rw [← Category.assoc, ht, Category.assoc, res_res])
    exact ⟨l, hl₁, fun c => (hl₂ c (hx.1 c c.2)).trans (hbc c)⟩

/-- The map to the product of the layers just below: `F(x) ⟶ ∏_{c ∈ cov} F(c)`. -/
noncomputable def toProd (F : Pᵒᵖ ⥤ M) {x : P} {cov : Set P} (hc : ∀ c ∈ cov, c < x)
    [HasProduct fun c : cov => F.obj (op c.1)] : F.obj (op x) ⟶ ∏ᶜ fun c : cov => F.obj (op c.1) :=
  Pi.lift fun c => res F (hc c c.2).le

theorem multiLift_iff_rlp (F : Pᵒᵖ ⥤ M) {x : P} {cov : Set P} (hc : ∀ c ∈ cov, c < x)
    [HasProduct fun c : cov => F.obj (op c.1)] :
    MultiLift J F x cov hc ↔ J.rlp (toProd F hc) := by
  constructor
  · intro h A B j hj
    refine ⟨fun {a d} sq => ?_⟩
    obtain ⟨l, hl₁, hl₂⟩ := h j hj a (fun c => d ≫ Pi.π _ c) (fun c => by
      rw [← Category.assoc, ← sq.w, Category.assoc, toProd, Pi.lift_π])
    exact ⟨⟨⟨l, hl₁,
        Pi.hom_ext _ _ fun c => by rw [Category.assoc, toProd, Pi.lift_π]; exact hl₂ c⟩⟩⟩
  · intro h A B j hj a t ht
    have sq : CommSq a j (toProd F hc) (Pi.lift t) := ⟨Pi.hom_ext _ _ fun c => by
      simp only [Category.assoc, toProd, Pi.lift_π]; exact (ht c).symm⟩
    have := h j hj
    refine ⟨sq.lift, sq.fac_left, fun c => ?_⟩
    have e := sq.fac_right =≫ Pi.π _ c
    simp only [Category.assoc, toProd, Pi.lift_π] at e
    exact e

/-! ## The Corollary of Thm 2.2 for a model category -/

open HomotopicalAlgebra

/-- **Corollary of Thm 2.2** (p. 40), for any model category `M` and a finite poset in which every
vertex is tree-like (the posets of DNNs): `F` is fibrant in the injective (left) structure iff each
map `F(x) → ∏_{c} F(c)` to the layers just below is a fibration of `M`. That is: fibrant at the
minimal vertices, a fibration along each arrow with one lower neighbour, and a multi-fibration at
each confluence. -/
theorem thm_2_2_cor [Finite P] [ModelCategory M] (F : Pᵒᵖ ⥤ M) (cov : P → Set P)
    (htree : ∀ x, TreeAt x (cov x)) :
    Fibrant (trivialCofibrations M) F ↔ ∀ x, Fibration (toProd F (htree x).1) := by
  rw [reedy]
  refine forall_congr' fun x => ?_
  rw [← multiLift_iff F (htree x), multiLift_iff_rlp, trivialCofibrations_rlp, fibration_iff]

/-- **Reedy form for a model category**: on any finite poset, `F` is fibrant iff every matching map
`F(x) → lim_{y<x} F(y)` is a fibration. -/
theorem fibrant_iff_matching [Finite P] [ModelCategory M] (F : Pᵒᵖ ⥤ M)
    [∀ x, HasLimit (matchDiag F x)] :
    Fibrant (trivialCofibrations M) F ↔ ∀ x, Fibration (matchingMap F x) := by
  rw [reedy]
  refine forall_congr' fun x => ?_
  rw [matchingLift_iff_rlp, trivialCofibrations_rlp, fibration_iff]

end ReedyModel
