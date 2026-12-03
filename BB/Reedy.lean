/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin §2.4, Theorem 2.2 for `M = Set`: fibrant objects on a finite poset

`C` is a finite poset (e.g. the poset of a DNN) and `F` a presheaf of sets on it
(`F.res : F x → F y` for `y ≤ x`). As in `Lurie.lean` (Lemmas 2.5–2.7), `F` is *fibrant* for the
left (injective) structure if every natural map `H → F` extends along every componentwise injective
`H → H'`.

* **Thm 2.2, `M = Set`** (`thm_2_2`): `F` is fibrant iff, for every `x`, the matching map
  `F(x) → lim_{y<x} F(y)` is surjective.
  - At a minimal vertex this says `F(x) ≠ ∅`.
  - At a vertex with one lower neighbour it says the restriction is onto (a "fibration along an
    arrow").
  - At a confluence it says the map to the limit of the lower layers is onto (the
  "multi-fibration"). These are the local conditions of the theorem, and Lemmas 2.5–2.7 are its
  three smallest cases.

Proof:
- (⇒) Extend along the boundary `∂x ⊂ y(x)` of a representable.
- (⇐) Induction on down-closed sets, adding a maximal element; there the surjectivity of the
  matching map provides the missing value.
-/

namespace Reedy

variable {P : Type} [PartialOrder P]

/-- A presheaf of sets on the poset `P`. -/
structure Psh (P : Type) [PartialOrder P] where
  /-- The value at each point. -/
  obj : P → Type
  /-- Restriction to a smaller point. -/
  res : ∀ {x y : P}, y ≤ x → obj x → obj y
  res_id : ∀ {x} (a : obj x), res le_rfl a = a
  res_comp : ∀ {x y z} (h₁ : y ≤ x) (h₂ : z ≤ y) (a : obj x),
      res h₂ (res h₁ a) = res (h₂.trans h₁) a

/-- Natural maps of presheaves. -/
def IsNat (H F : Psh P) (u : ∀ x, H.obj x → F.obj x) : Prop :=
  ∀ ⦃x y⦄ (h : y ≤ x) (a : H.obj x), u y (H.res h a) = F.res h (u x a)

/-- Fibrant for the left structure: extension along componentwise injective natural maps. -/
def Fibrant (F : Psh P) : Prop :=
  ∀ (H H' : Psh P) (η : ∀ x, H.obj x → H'.obj x), IsNat H H' η → (∀ x, Function.Injective (η x)) →
    ∀ u, IsNat H F u → ∃ u', IsNat H' F u' ∧ ∀ x a, u' x (η x a) = u x a

/-- The matching object `lim_{y<x} F(y)`: compatible families below `x`. -/
abbrev Matching (F : Psh P) (x : P) : Type :=
  {s : ∀ y, y < x → F.obj y // ∀ y z (hy : y < x) (hz : z < x) (h : z ≤ y),
      F.res h (s y hy) = s z hz}

/-- The matching map `F(x) → lim_{y<x} F(y)`. -/
def matching (F : Psh P) (x : P) (a : F.obj x) : Matching F x :=
  ⟨fun _ hy => F.res hy.le a, fun _ _ _ _ _ => F.res_comp _ _ _⟩

/-! ## (⇒): the boundary of a representable -/

/-- The boundary `∂x` of the representable `y(x)`: a point at `z < x`, empty elsewhere. -/
def bd (x : P) : Psh P where
  obj z := {_u : Unit // z < x}
  res h a := ⟨(), lt_of_le_of_lt h a.2⟩
  res_id _ := rfl
  res_comp _ _ _ := rfl

/-- The representable `y(x)`: a point at `z ≤ x`. -/
def rep (x : P) : Psh P where
  obj z := {_u : Unit // z ≤ x}
  res h a := ⟨(), h.trans a.2⟩
  res_id _ := rfl
  res_comp _ _ _ := rfl

theorem surjective_of_fibrant {F : Psh P} (hF : Fibrant F) (x : P) :
    Function.Surjective (matching F x) := by
  intro s
  obtain ⟨u', hu', hext⟩ := hF (bd x) (rep x) (fun _ a => ⟨(), a.2.le⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => Subtype.ext (Subsingleton.elim _ _)) (fun z a => s.1 z a.2)
    (fun y z h a => (s.2 _ _ _ _ h).symm)
  refine ⟨u' x (⟨(), le_rfl⟩ : (rep x).obj x), ?_⟩
  apply Subtype.ext; funext y hy
  change F.res hy.le (u' x (⟨(), le_rfl⟩ : (rep x).obj x)) = s.1 y hy
  exact (hu' hy.le _).symm.trans (hext y ⟨(), hy⟩)

/-! ## (⇐): extension by induction on down-closed sets -/

section Extension

variable [Fintype P] [DecidableEq P] {F H H' : Psh P} (η : ∀ x, H.obj x → H'.obj x)
  (hη : IsNat H H' η) (hinj : ∀ x, Function.Injective (η x)) (u : ∀ x, H.obj x → F.obj x)
  (hu : IsNat H F u) (hsurj : ∀ x, Function.Surjective (matching F x))

/-- A partial extension on a down-closed set `D`. -/
def PartialExt (D : Finset P) : Prop :=
  ∃ v : ∀ x, x ∈ D → H'.obj x → F.obj x,
    (∀ x hx a, v x hx (η x a) = u x a) ∧
    ∀ x y (hx : x ∈ D) (hy : y ∈ D) (h : y ≤ x) (b : H'.obj x),
      F.res h (v x hx b) = v y hy (H'.res h b)

omit [Fintype P] [DecidableEq P] in
include hη hinj hu hsurj in
theorem partialExt (n : ℕ) : ∀ D : Finset P, D.card = n →
    (∀ ⦃x y⦄, y ≤ x → x ∈ D → y ∈ D) → PartialExt η u D := by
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
    have hne : D.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hmax⟩ := D.exists_maximal hne
    set D' := D.erase m
    have hdown' : ∀ ⦃x y⦄, y ≤ x → x ∈ D' → y ∈ D' := fun x y h hx => by
      refine Finset.mem_erase.2 ⟨fun hym => ?_, hdown h (Finset.mem_of_mem_erase hx)⟩
      subst hym
      exact (Finset.mem_erase.1 hx).1 (le_antisymm (hmax (Finset.mem_of_mem_erase hx) h) h)
    obtain ⟨v, hvext, hvnat⟩ := ih D' (by rw [Finset.card_erase_of_mem hm]; omega) hdown'
    have hlow : ∀ y, y < m → y ∈ D' := fun y hy =>
      Finset.mem_erase.2 ⟨hy.ne, hdown hy.le hm⟩
    -- the value at `m`
    classical
    let fam (b : H'.obj m) : Matching F m :=
      ⟨fun y hy => v y (hlow y hy) (H'.res hy.le b), fun y z hy hz h => by
        rw [hvnat y z (hlow y hy) (hlow z hz) h, H'.res_comp]⟩
    let wm (b : H'.obj m) : F.obj m :=
      if hb : ∃ a, η m a = b then u m hb.choose else (hsurj m (fam b)).choose
    have hwm : ∀ b, matching F m (wm b) = fam b := by
      intro b
      by_cases hb : ∃ a, η m a = b
      · obtain ⟨a, rfl⟩ := hb
        apply Subtype.ext; funext y hy
        have hb : ∃ a', η m a' = η m a := ⟨a, rfl⟩
        have ha : hb.choose = a := hinj m hb.choose_spec
        simp only [matching, fam, wm, dif_pos hb, ha]
        rw [← hu hy.le, ← hη hy.le, hvext]
      · simp only [wm, dif_neg hb]; exact (hsurj m (fam b)).choose_spec
    refine ⟨fun x hx b => if h : x = m then h ▸ wm (h ▸ b) else v x (Finset.mem_erase.2 ⟨h, hx⟩) b,
      ?_, ?_⟩
    · intro x hx a
      by_cases h : x = m
      · subst h
        dsimp only
        rw [dif_pos rfl]
        show wm (η x a) = u x a
        have hb : ∃ a', η x a' = η x a := ⟨a, rfl⟩
        simp only [wm]; rw [dif_pos hb, hinj x hb.choose_spec]
      · simp only [dif_neg h, hvext]
    · intro x y hx hy hyx b
      by_cases hxm : x = m
      · subst hxm
        by_cases hym : y = x
        · subst hym; dsimp only; rw [dif_pos rfl, dif_pos rfl]
          exact (F.res_id _).trans (congrArg wm (H'.res_id b).symm)
        · have hlt : y < x := lt_of_le_of_ne hyx hym
          dsimp only
          rw [dif_pos rfl, dif_neg hym]
          exact congrArg (fun s : Matching F x => s.1 y hlt) (hwm b)
      · have hym : y ≠ m := fun hym => hxm (le_antisymm (hmax hx (hym ▸ hyx)) (hym ▸ hyx))
        dsimp only
        rw [dif_neg hxm, dif_neg hym]
        exact hvnat x y _ _ hyx b

end Extension

/-- **Thm 2.2 for `M = Set`** (p. 39): on a finite poset, a presheaf of sets is fibrant for the left
(injective) structure iff every matching map `F(x) → lim_{y<x} F(y)` is surjective. -/
theorem thm_2_2 [Finite P] (F : Psh P) :
    Fibrant F ↔ ∀ x, Function.Surjective (matching F x) := by
  have := Fintype.ofFinite P
  classical
  refine ⟨surjective_of_fibrant, fun hsurj H H' η hη hinj u hu => ?_⟩
  obtain ⟨v, hvext, hvnat⟩ := partialExt η hη hinj u hu hsurj _ Finset.univ rfl
    (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨fun x => v x (Finset.mem_univ x), fun x y h b => (hvnat x y _ _ h b).symm,
    fun x a => hvext x _ a⟩

/-- On the two-point poset `0 < 1` (the Shadoks), the matching condition reads exactly as Lemma 2.5:
`F(0) ≠ ∅` (matching at the minimum) and `F(1) → F(0)` surjective (matching at `1`). -/
theorem thm_2_2_shadoks (F : Psh (Fin 2)) :
    Fibrant F ↔
      Nonempty (F.obj 0) ∧ Function.Surjective (F.res (show (0 : Fin 2) ≤ 1 by decide)) := by
  rw [thm_2_2]
  constructor
  · intro h
    refine ⟨?_, fun b => ?_⟩
    · obtain ⟨a, -⟩ := h 0 ⟨fun y hy => absurd hy (by fin_cases y <;> decide),
        fun y _ hy => absurd hy (by fin_cases y <;> decide)⟩
      exact ⟨a⟩
    · obtain ⟨a, ha⟩ := h 1 ⟨fun y hy => (show y = 0 by fin_cases y <;> simp_all) ▸ b,
        fun y z hy hz hzy => by
        obtain rfl : y = 0 := by fin_cases y <;> simp_all
        obtain rfl : z = 0 := by fin_cases z <;> simp_all
        exact F.res_id _⟩
      exact ⟨a, congrArg (fun s : Matching F 1 => s.1 0 (by decide)) ha⟩
  · rintro ⟨⟨a0⟩, hs⟩ x s
    fin_cases x
    · exact ⟨a0, Subtype.ext (funext fun y => funext fun hy =>
        absurd hy (by fin_cases y <;> decide))⟩
    · obtain ⟨a, ha⟩ := hs (s.1 0 (by decide))
      refine ⟨a, Subtype.ext (funext fun y => funext fun hy => ?_)⟩
      obtain rfl : y = 0 := by fin_cases y <;> simp_all
      exact ha

/-! ## The local form of Thm 2.2 on tree-like posets (the posets of DNNs, Thm 1.2) -/

/-- `x` is tree-like with lower covers `cov`: every `y < x` lies below exactly one `c ∈ cov`. -/
def TreeAt (x : P) (cov : Set P) : Prop := (∀ c ∈ cov, c < x) ∧ ∀ y, y < x → ∃! c, c ∈ cov ∧ y ≤ c

lemma res_congr (F : Psh P) {cov : Set P} (t : ∀ c : cov, F.obj c) {c c' : cov} (h : c = c')
    {y : P} (h₁ : y ≤ c) (h₂ : y ≤ c') : F.res h₁ (t c) = F.res h₂ (t c') := by
  subst h; rfl

/-- At a tree-like vertex the matching object is the product of the layers just below:
`lim_{y<x} F(y) ≃ ∏_{c ∈ cov} F(c)`. -/
noncomputable def matchingEquiv (F : Psh P) {x : P} {cov : Set P} (hx : TreeAt x cov) :
    Matching F x ≃ ∀ c : cov, F.obj c :=
  have hc : ∀ y (hy : y < x), (hx.2 y hy).choose ∈ cov ∧ y ≤ (hx.2 y hy).choose :=
    fun y hy => (hx.2 y hy).choose_spec.1
  { toFun := fun s c => s.1 c (hx.1 c c.2)
    invFun := fun t => ⟨fun y hy => F.res (hc y hy).2 (t ⟨_, (hc y hy).1⟩), fun y z hy hz h => by
      have e : (hx.2 z hz).choose = (hx.2 y hy).choose :=
        (hx.2 z hz).unique (hc z hz) ⟨(hc y hy).1, h.trans (hc y hy).2⟩
      rw [F.res_comp]
      exact res_congr F t (c := ⟨_, (hc y hy).1⟩) (c' := ⟨_, (hc z hz).1⟩) (Subtype.ext e.symm) _ _⟩
    left_inv := fun s => Subtype.ext <| funext fun y => funext fun hy => by
      change F.res (hc y hy).2 (s.1 _ _) = s.1 y hy
      exact s.2 _ _ _ _ _
    right_inv := fun t => funext fun c => by
      change F.res (hc c (hx.1 c c.2)).2 (t ⟨_, (hc c (hx.1 c c.2)).1⟩) = t c
      have e : (hx.2 c (hx.1 c c.2)).choose = c :=
        ((hx.2 c (hx.1 c c.2)).unique (hc c (hx.1 c c.2)) ⟨c.2, le_rfl⟩)
      exact (res_congr F t (c := ⟨_, (hc c (hx.1 c c.2)).1⟩) (c' := c) (Subtype.ext e) _
        le_rfl).trans
        (F.res_id _) }

/-- **Thm 2.2, local form** (`M = Set`, tree-like poset): `F` is fibrant iff at every vertex the map
to the product of the layers just below, `F(x) → ∏_{c} F(c)`, is surjective. That is: nonempty at
the minimal vertices, a fibration (surjection) along an arrow with one lower neighbour, and a
multi-fibration at a confluence. -/
theorem thm_2_2_tree [Finite P] (F : Psh P) (cov : P → Set P)
    (htree : ∀ x, TreeAt x (cov x)) :
    Fibrant F ↔ ∀ x, Function.Surjective fun a : F.obj x =>
      fun c : cov x => F.res (htree x |>.1 c c.2).le a := by
  rw [thm_2_2]
  refine forall_congr' fun x => ?_
  have : (fun a : F.obj x => fun c : cov x => F.res (htree x |>.1 c c.2).le a) =
      matchingEquiv F (htree x) ∘ matching F x := rfl
  rw [this, EquivLike.comp_surjective]

end Reedy

/-! ## Erratum: the relative statement of Thm 2.2 (for morphisms `φ : F → F'`)

The paper states Thm 2.2 for morphisms: `φ` is a fibration iff each `φ_x` is a fibration of `M` and
`F` satisfies the local (matching) conditions. With `F' = 1` this is the Corollary (`thm_2_2`,
correct). For a general `F'` both directions fail already for `M = Set` on the Shadoks `0 < 1`. The
correct condition (Reedy) is on the *relative* matching maps `F(x) → F'(x) ×_{M_x F'} M_x F`. -/

namespace Reedy

variable {P : Type} [PartialOrder P]

/-- `φ : F → F'` is a fibration of the injective structure: right lifting against levelwise
injective natural maps. -/
def FibMap {F F' : Psh P} (φ : ∀ x, F.obj x → F'.obj x) : Prop :=
  ∀ (H H' : Psh P) (η : ∀ x, H.obj x → H'.obj x), IsNat H H' η → (∀ x, Function.Injective (η x)) →
    ∀ u, IsNat H F u → ∀ u'', IsNat H' F' u'' → (∀ x a, u'' x (η x a) = φ x (u x a)) →
      ∃ l, IsNat H' F l ∧ (∀ x a, l x (η x a) = u x a) ∧ ∀ x b, φ x (l x b) = u'' x b

/-- The empty presheaf. -/
def emptyPsh (P : Type) [PartialOrder P] : Psh P where
  obj _ := Empty
  res _ a := a
  res_id _ := rfl
  res_comp _ _ _ := rfl

/-- **Erratum (Thm 2.2, ⇒)**: the identity of the empty presheaf on the Shadoks is a fibration, but
`F = ∅` is not fibrant (`F(0) = ∅`), so the paper's condition "F satisfies the local conditions" is
not necessary. -/
theorem thm_2_2_relative_necessity_false :
    FibMap (F := emptyPsh (Fin 2)) (F' := emptyPsh (Fin 2)) (fun _ a => a) ∧
      ¬ Fibrant (emptyPsh (Fin 2)) := by
  refine ⟨fun H H' η _ _ u hu u'' hu'' hc => ⟨u'', hu'', fun x a => (hc x a).trans rfl,
    fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨⟨a⟩, -⟩ := (thm_2_2_shadoks _).1 h
  exact a.elim

/-- `F`: constant `Bool`, identity restrictions (fibrant). -/
def constBool : Psh (Fin 2) where
  obj _ := Bool
  res _ a := a
  res_id _ := rfl
  res_comp _ _ _ := rfl

/-- `F'`: `F'(1) = Bool`, `F'(0) = {false}`. -/
def boolOne : Psh (Fin 2) where
  obj z := {b : Bool // z = 0 → b = false}
  res {_ y} _ b := ⟨b.1 && decide (y ≠ 0), fun hy => by simp [hy]⟩
  res_id {x} b := Subtype.ext <| by
    rcases b with ⟨b, hb⟩
    by_cases hx : x = 0
    · simp [hx, hb hx]
    · simp [hx]
  res_comp {x y z} h₁ h₂ b := Subtype.ext <| by
    by_cases hz : z = 0
    · simp [hz]
    · have hy : y ≠ 0 := fun hy => hz (le_antisymm (hy ▸ h₂) (Fin.zero_le _))
      simp [hy, hz]

/-- `φ = (id, const false)`: levelwise surjective and natural. -/
def phiBool (x : Fin 2) (b : Bool) : boolOne.obj x :=
  ⟨b && decide (x ≠ 0), fun hx => by simp [hx]⟩

/-- **Erratum (Thm 2.2, ⇐)**: on the Shadoks, `φ : F → F'` with `F` fibrant and every `φ_x` onto (a
fibration of `Set`), yet `φ` is not a fibration. The relative matching map
`F(1) → F'(1) ×_{F'(0)} F(0)` (`Bool → Bool × Bool`) is not onto. -/
theorem thm_2_2_relative_sufficiency_false :
    Fibrant constBool ∧ IsNat constBool boolOne phiBool ∧
      (∀ x, Function.Surjective (phiBool x)) ∧
          ¬ FibMap (F := constBool) (F' := boolOne) phiBool := by
  refine ⟨(thm_2_2_shadoks _).2 ⟨⟨true⟩, fun b => ⟨b, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro x y h b
    apply Subtype.ext
    change (b && decide (y ≠ 0)) = ((b && decide (x ≠ 0)) && decide (y ≠ 0))
    revert b; intro (b : Bool)
    by_cases hy : y = 0
    · cases b <;> simp [hy]
    · have hx : x ≠ 0 := fun hx => hy (le_antisymm (hx ▸ h) (Fin.zero_le _))
      simp [hx, hy]
  · intro x ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    change (c && decide (x ≠ 0)) = c
    by_cases hx : x = 0
    · simp [hx, hc hx]
    · simp [hx]
  · intro h
    -- lift `bd 1 ⊂ rep 1`: `u = true` at `0`, `u'' = false` at `1`
    obtain ⟨l, hl, hext, hφ⟩ := h (bd 1) (rep 1) (fun _ a => ⟨(), a.2.le⟩) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => Subtype.ext (Subsingleton.elim _ _)) (fun _ _ => true) (fun _ _ _ _ => rfl)
      (fun z _ => ⟨false, fun _ => rfl⟩)
          (fun _ y _ _ => Subtype.ext (Bool.false_and (decide (y ≠ 0))).symm)
      (fun z a => Subtype.ext (by
        change false = (true && decide (z ≠ 0))
        have : z = 0 := by have := a.2; fin_cases z <;> simp_all
        simp [this]))
    have h1 : l 1 ⟨(), le_rfl⟩ = false := by
      have := congrArg Subtype.val (hφ 1 ⟨(), le_rfl⟩)
      revert this; generalize l 1 ⟨(), le_rfl⟩ = c; revert c; intro (c : Bool); cases c
      · intro _; rfl
      · simp [phiBool]
    have h0 := hext 0 ⟨(), by decide⟩
    have hn := hl (show (0 : Fin 2) ≤ 1 by decide) ⟨(), le_rfl⟩
    exact Bool.noConfusion (h0.symm.trans (hn.trans h1) : (true : Bool) = false)

end Reedy
