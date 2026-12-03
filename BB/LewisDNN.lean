/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Glue
import BB.LewisTree

/-!
# Prop B.1 for real DNN posets (residual blocks, inception)

The posets of real networks (Thm 1.2, with forks) are not forests: in a residual block one layer
lies below the two maximal points (the input and the tang of the join). This file realizes such
posets as prime spectra by iterating the general gluing `Lewis.glue` (a fibre product over a product
of fields). Ingredients:

* `GlueP X m Y z`: the abstract glued poset. Its underlying set is `(X ∖ {m j}) ⊔ Y`, with
  `x ≤ y ⟺ ∃ j, x ≤ m j ∧ z j ≤ y`. `glue` realizes it (`Rz.glue`).
* `Rz Y`: a realization of `Y` (a ring and `Spec B ≃o Y`), with *closing* and *marking* maps to
  `k^r`. These track which points get identified, so that gluings can be chained.
* Base pieces:
  - `K[[x]]`, realizing the chain `0 < 1`;
  - `ℚ[X]` localized at `r` points, a semilocal domain realizing the *fan*: one generic point below
    `r` closed points.
* `resblock` and `inception`: the posets of a residual block and of an inception module, computed by
  `scripts/fork.py` (`Net(n, edges).le`), are prime spectra.
-/

open IsLocalRing PowerSeries

namespace Lewis

/-! ## The abstract glued poset -/

/-- `(X ∖ {m j}) ⊔ Y`. -/
inductive GlueP (X : Type) {r : ℕ} (m : Fin r → X) (Y : Type) (_z : Fin r → Y) : Type
  | inl (x : {x : X // ∀ j, x ≠ m j})
  | inr (y : Y)

namespace GlueP

variable {X Y : Type} [PartialOrder X] [PartialOrder Y] {r : ℕ} {m : Fin r → X} {z : Fin r → Y}

/-- The order: `x ≤ y` iff `x ≤ m j` and `z j ≤ y` for some `j`. -/
def le : GlueP X m Y z → GlueP X m Y z → Prop
  | .inl a, .inl b => a.1 ≤ b.1
  | .inr a, .inr b => a ≤ b
  | .inl a, .inr b => ∃ j, a.1 ≤ m j ∧ z j ≤ b
  | .inr _, .inl _ => False

instance : PartialOrder (GlueP X m Y z) where
  le := le
  le_refl a := by cases a <;> exact le_rfl
  le_trans := by
    rintro (a | a) (b | b) (c | c) h₁ h₂
    · exact le_trans (α := X) h₁ h₂
    · obtain ⟨j, u, v⟩ := (h₂ : ∃ j, b.1 ≤ m j ∧ z j ≤ c)
      exact ⟨j, (show a.1 ≤ b.1 from h₁).trans u, v⟩
    · exact (h₂ : False).elim
    · obtain ⟨j, u, v⟩ := (h₁ : ∃ j, a.1 ≤ m j ∧ z j ≤ b)
      exact ⟨j, u, v.trans (show b ≤ c from h₂)⟩
    · exact (h₁ : False).elim
    · exact (h₁ : False).elim
    · exact (h₂ : False).elim
    · exact le_trans (α := Y) h₁ h₂
  le_antisymm := by
    rintro (a | a) (b | b) h₁ h₂
    · exact congrArg GlueP.inl (Subtype.ext (le_antisymm (α := X) h₁ h₂))
    · exact (h₂ : False).elim
    · exact (h₁ : False).elim
    · exact congrArg GlueP.inr (le_antisymm (α := Y) h₁ h₂)

instance [DecidableRel (· ≤ · : X → X → Prop)] [DecidableRel (· ≤ · : Y → Y → Prop)] :
    DecidableRel (· ≤ · : GlueP X m Y z → GlueP X m Y z → Prop)
  | .inl a, .inl b => inferInstanceAs (Decidable (a.1 ≤ b.1))
  | .inr a, .inr b => inferInstanceAs (Decidable (a ≤ b))
  | .inl a, .inr b => inferInstanceAs (Decidable (∃ j, a.1 ≤ m j ∧ z j ≤ b))
  | .inr _, .inl _ => inferInstanceAs (Decidable False)

/-- `GlueP ≃ (X ∖ m) ⊕ Y`. -/
def equivSum : GlueP X m Y z ≃ {x : X // ∀ j, x ≠ m j} ⊕ Y where
  toFun | .inl a => .inl a | .inr b => .inr b
  invFun | .inl a => .inl a | .inr b => .inr b
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance [Fintype X] [DecidableEq X] [Fintype Y] : Fintype (GlueP X m Y z) :=
  Fintype.ofEquiv _ equivSum.symm

instance [DecidableEq X] [DecidableEq Y] : DecidableEq (GlueP X m Y z) :=
  equivSum.decidableEq

/-- Transport along order isomorphisms preserving the marked points. -/
def congr {X' Y' : Type} [PartialOrder X'] [PartialOrder Y'] {m' : Fin r → X'} {z' : Fin r → Y'}
    (φ : X ≃o X') (ψ : Y ≃o Y') (hm : ∀ j, φ (m j) = m' j) (hz : ∀ j, ψ (z j) = z' j) :
    GlueP X m Y z ≃o GlueP X' m' Y' z' where
  toFun
    | .inl a => .inl ⟨φ a.1, fun j h => a.2 j (φ.injective (h.trans (hm j).symm))⟩
    | .inr b => .inr (ψ b)
  invFun
    | .inl a => .inl ⟨φ.symm a.1, fun j h => a.2 j (by rw [← hm j, ← h]; simp)⟩
    | .inr b => .inr (ψ.symm b)
  left_inv a := by
    rcases a with a | b
    · exact congrArg GlueP.inl (Subtype.ext (φ.symm_apply_apply a.1))
    · exact congrArg GlueP.inr (ψ.symm_apply_apply b)
  right_inv a := by
    rcases a with a | b
    · exact congrArg GlueP.inl (Subtype.ext (φ.apply_symm_apply a.1))
    · exact congrArg GlueP.inr (ψ.apply_symm_apply b)
  map_rel_iff' {a b} := by
    rcases a with a | a <;> rcases b with b | b
    · exact φ.le_iff_le
    · change (∃ j, φ a.1 ≤ m' j ∧ z' j ≤ ψ b) ↔ ∃ j, a.1 ≤ m j ∧ z j ≤ b
      simp only [← hm, ← hz, φ.le_iff_le, ψ.le_iff_le]
    · exact Iff.rfl
    · exact ψ.le_iff_le

end GlueP

/-! ## Realizations with marked points -/

/-- A realization of `Y`: a commutative ring with `Spec B ≃o Y`. -/
structure Rz (Y : Type) [PartialOrder Y] where
  /-- The ring. -/
  B : Type
  inst : CommRing B
  /-- The order isomorphism from its prime spectrum. -/
  φ : PrimeSpectrum B ≃o Y

attribute [instance] Rz.inst

variable {k : Type} [Field k] {r : ℕ}

/-- The point `ker (evⱼ ∘ g)`. -/
def pt {B : Type} [CommRing B] (g : B →+* (Fin r → k)) (j : Fin r) : PrimeSpectrum B :=
  ⟨RingHom.ker ((Pi.evalRingHom (fun _ => k) j).comp g), RingHom.ker_isPrime _⟩

/-- `g` marks the points `z` of the realization. -/
def Rz.Marks {Y : Type} [PartialOrder Y] (R : Rz Y) (g : R.B →+* (Fin r → k)) (z : Fin r → Y) :
    Prop := ∀ j, R.φ (pt g j) = z j

/-- `f` closes the points `m`: it is onto, and its points are `m`. -/
def Rz.Closes {X : Type} [PartialOrder X] (R : Rz X) (f : R.B →+* (Fin r → k)) (m : Fin r → X) :
    Prop := Function.Surjective f ∧ R.Marks f m

/-! ## Gluing realizations -/

section GlueRz

variable {X Y : Type} [PartialOrder X] [PartialOrder Y]

/-- `Glue f g ≃o GlueP (Spec A) (pt f) (Spec B) (pt g)` (same carrier, same order). -/
def glueEquivP {A B : Type} [CommRing A] [CommRing B] (f : A →+* (Fin r → k))
    (g : B →+* (Fin r → k)) :
    Glue f g ≃o GlueP (PrimeSpectrum A) (pt f) (PrimeSpectrum B) (pt g) where
  toFun
    | .inl Q => .inl ⟨Q.1, fun j h => Q.2 j (congrArg PrimeSpectrum.asIdeal h)⟩
    | .inr q => .inr q
  invFun
    | .inl Q => .inl ⟨Q.1, fun j h => Q.2 j (PrimeSpectrum.ext h)⟩
    | .inr q => .inr q
  left_inv a := by rcases a with a | a <;> rfl
  right_inv a := by rcases a with a | a <;> rfl
  map_rel_iff' {a b} := by rcases a with a | a <;> rcases b with b | b <;> exact Iff.rfl

/-- The realization of the glued poset by the fibre product. -/
@[reducible] noncomputable def Rz.glue (RA : Rz X) (RB : Rz Y) {m : Fin r → X} {z : Fin r → Y}
    {f : RA.B →+* (Fin r → k)} {g : RB.B →+* (Fin r → k)} (hf : RA.Closes f m) (hg : RB.Marks g z) :
    Rz (GlueP X m Y z) where
  B := pb f g
  inst := inferInstance
  φ := (Lewis.glue hf.1).trans ((glueEquivP f g).trans (GlueP.congr RA.φ RB.φ hf.2 hg))

lemma glue_comap₂ {A B : Type} [CommRing A] [CommRing B] {f : A →+* (Fin r → k)}
    {g : B →+* (Fin r → k)} (hf : Function.Surjective f) (q : PrimeSpectrum B) :
    Lewis.glue hf (PrimeSpectrum.comap (p₂ f g) q) = .inr q :=
  (isoOf _ (ψG_le hf) (ψG_surj hf)).symm_apply_apply (.inr q)

/-- Markings of the `B`-side survive the gluing. -/
lemma Rz.glue_marks (RA : Rz X) (RB : Rz Y) {m : Fin r → X} {z : Fin r → Y}
    {f : RA.B →+* (Fin r → k)} {g : RB.B →+* (Fin r → k)} (hf : RA.Closes f m) (hg : RB.Marks g z)
    {k' : Type} [Field k'] {r' : ℕ} {h : RB.B →+* (Fin r' → k')} {z' : Fin r' → Y}
    (hh : RB.Marks h z') :
    (RA.glue RB hf hg).Marks (h.comp (p₂ f g)) (fun j => .inr (z' j)) := by
  intro j
  have e : pt (h.comp (p₂ f g)) j = PrimeSpectrum.comap (p₂ f g) (pt h j) := PrimeSpectrum.ext rfl
  change GlueP.congr RA.φ RB.φ hf.2 hg
      (glueEquivP f g (Lewis.glue hf.1 (pt (h.comp (p₂ f g)) j))) = _
  rw [e, glue_comap₂]
  change GlueP.inr (RB.φ (pt h j)) = _
  rw [hh j]

/-- Closings of the `B`-side survive the gluing. -/
lemma Rz.glue_closes (RA : Rz X) (RB : Rz Y) {m : Fin r → X} {z : Fin r → Y}
    {f : RA.B →+* (Fin r → k)} {g : RB.B →+* (Fin r → k)} (hf : RA.Closes f m) (hg : RB.Marks g z)
    {k' : Type} [Field k'] {r' : ℕ} {h : RB.B →+* (Fin r' → k')} {z' : Fin r' → Y}
    (hh : RB.Closes h z') :
    (RA.glue RB hf hg).Closes (h.comp (p₂ f g)) (fun j => .inr (z' j)) :=
  ⟨hh.1.comp (p₂_surj f g hf.1), RA.glue_marks RB hf hg hh.2⟩

/-- Selecting one marked point. -/
def sel {B : Type} [CommRing B] (g : B →+* (Fin r → k)) (j : Fin r) : B →+* (Fin 1 → k) :=
  (RingHom.pi fun _ => Pi.evalRingHom (fun _ => k) j).comp g

lemma Rz.Marks.sel {R : Rz Y} {g : R.B →+* (Fin r → k)} {z : Fin r → Y}
    (h : R.Marks g z) (j : Fin r) :
    R.Marks (Lewis.sel g j) (fun _ => z j) := fun _ =>
        (congrArg R.φ (PrimeSpectrum.ext rfl)).trans (h j)

lemma Rz.Closes.sel {R : Rz Y} {g : R.B →+* (Fin r → k)} {z : Fin r → Y} (h : R.Closes g z)
    (j : Fin r) : R.Closes (Lewis.sel g j) (fun _ => z j) :=
  ⟨fun v => by
    obtain ⟨b, hb⟩ := h.1 (fun _ => v 0)
    refine ⟨b, funext fun i => ?_⟩
    change (g b) j = v i
    fin_cases i
    exact congrFun hb j, h.2.sel j⟩

end GlueRz

/-! ## Base pieces -/

/-- The chain `0 < 1`, realized by `K[[x]]` with its closed point marked. -/
noncomputable def dvrRz (K : Type) [Field K] : Rz (Fin 2) where
  B := K⟦X⟧
  inst := inferInstance
  φ := (isoOf (fun i : Fin 2 => if i = 0 then (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K⟦X⟧)
      else closedPt (constantCoeff : K⟦X⟧ →+* K))
    (by
      intro a b
      have hm := ps_ker_ne_bot K
      fin_cases a <;> fin_cases
          b <;> simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, closedPt, Fin.zero_eta,
          ← PrimeSpectrum.asIdeal_le_asIdeal, le_bot_iff, nonpos_iff_eq_zero, iff_false, ne_eq,
          Std.le_refl, bot_le, zero_le]
      exact fun h => hm h)
    (by
      intro P
      rcases ps_cases K P with h | h
      · exact ⟨0, PrimeSpectrum.ext h.symm⟩
      · exact ⟨1, PrimeSpectrum.ext h.symm⟩)).symm

/-- The residue map of `K[[x]]`. -/
noncomputable def dvrRes (K : Type) [Field K] : (dvrRz K).B →+* (Fin 1 → K) :=
  RingHom.pi fun _ => (constantCoeff : K⟦X⟧ →+* K)

lemma dvr_closes (K : Type) [Field K] : (dvrRz K).Closes (dvrRes K) (fun _ => 1) := by
  refine ⟨fun v => ⟨C (v 0), funext fun i => ?_⟩, fun j => ?_⟩
  · change constantCoeff (C (v 0)) = v i
    fin_cases i; simp
  have e : pt (dvrRes K) j = closedPt (constantCoeff : K⟦X⟧ →+* K) := PrimeSpectrum.ext rfl
  rw [e]
  refine (OrderIso.symm_apply_eq _).2 ?_
  change closedPt _ = (if (1 : Fin 2) = 0 then (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K⟦X⟧)
    else closedPt (constantCoeff : K⟦X⟧ →+* K))
  exact (if_neg (by decide)).symm

/-! ## The fan: a semilocal domain -/

/-- The fan: one bottom point below `r` incomparable points. -/
inductive Fan (r : ℕ)
  | bot
  | pt (j : Fin r)
  deriving DecidableEq

namespace Fan

/-- The order of the fan. -/
def le {r : ℕ} : Fan r → Fan r → Prop
  | bot, _ => True
  | pt i, pt j => i = j
  | pt _, bot => False

instance (r : ℕ) : PartialOrder (Fan r) where
  le := le
  le_refl a := by cases a <;> trivial
  le_trans a b c h₁ h₂ := by
    cases a <;> cases b <;> cases c
    · trivial
    · trivial
    · trivial
    · trivial
    · exact (h₁ : False).elim
    · exact (h₁ : False).elim
    · exact (h₂ : False).elim
    · exact (h₁ : _ = _).trans h₂
  le_antisymm a b h₁ h₂ := by
    cases a <;> cases b
    · rfl
    · exact (h₂ : False).elim
    · exact (h₁ : False).elim
    · exact congrArg _ (h₁ : _ = _)

instance (r : ℕ) : DecidableRel (· ≤ · : Fan r → Fan r → Prop)
  | bot, _ => isTrue trivial
  | pt _, bot => isFalse id
  | pt i, pt j => inferInstanceAs (Decidable (i = j))

/-- `Fan r ≃ Option (Fin r)`. -/
def equivOption (r : ℕ) : Fan r ≃ Option (Fin r) where
  toFun | bot => none | pt j => some j
  invFun | none => bot | some j => pt j
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance (r : ℕ) : Fintype (Fan r) := Fintype.ofEquiv _ (equivOption r).symm

end Fan

section Semilocal

open Polynomial

variable (K : Type) [Field K] [CharZero K] (r : ℕ)

/-- Evaluation at the nodes `0, 1, …, r - 1`. -/
noncomputable def evAll : K[X] →+* (Fin r → K) := RingHom.pi fun j => evalRingHom ((j : ℕ) : K)

/-- Polynomials that vanish at no node. -/
def Mr : Submonoid K[X] where
  carrier := {p | ∀ j : Fin r, p.eval ((j : ℕ) : K) ≠ 0}
  mul_mem' {a b} ha hb j := by simp [eval_mul, ha j, hb j]
  one_mem' j := by simp

lemma mem_Mr {p : K[X]} : p ∈ Mr K r ↔ ∀ j : Fin r, p.eval ((j : ℕ) : K) ≠ 0 := Iff.rfl

/-- The semilocal domain `K[X]` localized away from the nodes' complement. -/
abbrev Sr := Localization (Mr K r)

variable [NeZero r]

lemma Mr_le : Mr K r ≤ nonZeroDivisors K[X] := fun p hp =>
  mem_nonZeroDivisors_of_ne_zero fun h => (mem_Mr K r).1 hp 0 (by simp [h])

instance : IsDomain (Sr K r) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (Mr_le K r)

/-- The residue map `Sr → K^r`, `p/q ↦ (p(j)/q(j))_j`. -/
noncomputable def ρ : Sr K r →+* (Fin r → K) :=
  IsLocalization.lift (M := Mr K r) (g := evAll K r) fun y =>
    Pi.isUnit_iff.2 fun j => isUnit_iff_ne_zero.2 ((mem_Mr K r).1 y.2 j)

omit [NeZero r] in
lemma ρ_alg (p : K[X]) :
    ρ K r (algebraMap K[X] (Sr K r) p) = evAll K r p := IsLocalization.lift_eq _ _

omit [NeZero r] in
lemma ρ_surj : Function.Surjective (ρ K r) := by
  intro v
  have hinj : Set.InjOn (fun j : Fin r => ((j : ℕ) : K)) (Finset.univ : Finset (Fin r)) :=
    fun a _ b _ h => Fin.ext (by
      have h' : ((a : ℕ) : K) = ((b : ℕ) : K) := h
      exact_mod_cast h')
  refine ⟨algebraMap _ _ (Lagrange.interpolate Finset.univ (fun j : Fin r => ((j : ℕ) : K)) v), ?_⟩
  rw [ρ_alg]
  funext j
  exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ j)

omit [NeZero r] in
lemma mem_pt_ρ (j : Fin r) (x : Sr K r) : x ∈ (pt (ρ K r) j).asIdeal ↔ ρ K r x j = 0 := Iff.rfl

omit [NeZero r] in
lemma under_pt (j : Fin r) :
    (pt (ρ K r) j).asIdeal.under K[X] = RingHom.ker (evalRingHom ((j : ℕ) : K)) := by
  ext p
  change ρ K r (algebraMap _ _ p) j = 0 ↔ _
  rw [ρ_alg]; rfl

omit [NeZero r] in
lemma Xsub_mem (j : Fin r) :
    algebraMap K[X] (Sr K r) (Polynomial.X - Polynomial.C ((j : ℕ) : K)) ∈
    (pt (ρ K r) j).asIdeal := by
  change ρ K r _ j = 0
  rw [ρ_alg]; simp [evAll]

lemma pt_ne_bot (j : Fin r) : (pt (ρ K r) j).asIdeal ≠ ⊥ := fun h => by
  have := Xsub_mem K r j
  rw [h, Ideal.mem_bot, ← map_zero (algebraMap K[X] (Sr K r))] at this
  exact Polynomial.X_sub_C_ne_zero _ (IsLocalization.injective _ (Mr_le K r) this)

/-- `Fan r → Spec Sr`. -/
noncomputable def ψfan : Fan r → PrimeSpectrum (Sr K r)
  | .bot => ⟨⊥, Ideal.isPrime_bot⟩
  | .pt j => pt (ρ K r) j

lemma ψfan_le (a b : Fan r) : ψfan K r a ≤ ψfan K r b ↔ a ≤ b := by
  rcases a with _ | i <;> rcases b with _ | j
  · exact iff_of_true le_rfl trivial
  · exact iff_of_true (show (⊥ : Ideal (Sr K r)) ≤ _ from bot_le) trivial
  · exact iff_of_false (fun h => pt_ne_bot K r i (le_bot_iff.1 h)) id
  · change _ ↔ i = j
    constructor
    · intro h
      have hx :
          ρ K r (algebraMap K[X] (Sr K r) (Polynomial.X - Polynomial.C ((i : ℕ) : K))) j = 0 :=
        h (Xsub_mem K r i)
      rw [ρ_alg] at hx
      simp only [evAll, RingHom.pi_apply, coe_evalRingHom, eval_sub, eval_X, eval_C,
        sub_eq_zero] at hx
      exact Fin.ext (by exact_mod_cast hx.symm)
    · rintro rfl; exact le_rfl

lemma ψfan_surj : Function.Surjective (ψfan K r) := by
  classical
  intro P
  by_cases hP : P.asIdeal = ⊥
  · exact ⟨.bot, PrimeSpectrum.ext hP.symm⟩
  have := P.isPrime
  set p := P.asIdeal.under K[X]
  have hdis : Disjoint (Mr K r : Set K[X]) p :=
    (IsLocalization.disjoint_under_iff (Mr K r) (Sr K r) P.asIdeal).2 P.isPrime.ne_top
  have hp_ne : p ≠ ⊥ := by
    intro h
    apply hP
    rw [← IsLocalization.map_under (Mr K r) (Sr K r) P.asIdeal]
    change Ideal.map _ p = ⊥
    rw [h, Ideal.map_bot]
  -- prime avoidance: `p ⊆ ⋃ⱼ ker evⱼ`
  have hcov : (p : Set K[X]) ⊆ ⋃ j ∈ (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)),
      (RingHom.ker (evalRingHom ((j : ℕ) : K)) : Set K[X]) := by
    intro a ha
    have : a ∉ Mr K r := fun hM => Set.disjoint_left.1 hdis hM ha
    rw [mem_Mr] at this
    push Not at this
    obtain ⟨j, hj⟩ := this
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ j)) hj
  obtain ⟨j, -, hj⟩ := (Ideal.subset_union_prime 0 0 (fun j _ _ _ => RingHom.ker_isPrime _)).1 hcov
  have : p.IsPrime := Ideal.IsPrime.under K[X] P.asIdeal
  have hpj : p = RingHom.ker (evalRingHom ((j : ℕ) : K)) :=
    (IsPrime.to_maximal_ideal hp_ne).eq_of_le (RingHom.ker_isPrime _).ne_top hj
  refine ⟨.pt j, PrimeSpectrum.ext ?_⟩
  change (pt (ρ K r) j).asIdeal = P.asIdeal
  rw [← IsLocalization.map_under (Mr K r) (Sr K r) P.asIdeal,
    ← IsLocalization.map_under (Mr K r) (Sr K r) (pt (ρ K r) j).asIdeal, under_pt]
  exact congrArg _ hpj.symm

/-- **The fan is a prime spectrum**, with the `r` closed points marked by `ρ`. -/
@[reducible] noncomputable def fanRz : Rz (Fan r) where
  B := Sr K r
  inst := inferInstance
  φ := (isoOf _ (ψfan_le K r) (ψfan_surj K r)).symm

lemma fan_closes : (fanRz K r).Closes (ρ K r) (fun j => .pt j) :=
  ⟨ρ_surj K r, fun j => (isoOf _ (ψfan_le K r) (ψfan_surj K r)).symm_apply_apply (.pt j)⟩

/-- The generic point of the fan, marked by `Sr ↪ Frac Sr`. -/
noncomputable def genMark : (fanRz K r).B →+* (Fin 1 → FractionRing (Sr K r)) :=
  RingHom.pi fun _ => algebraMap (Sr K r) (FractionRing (Sr K r))

lemma fan_gen : (fanRz K r).Marks (genMark K r) (fun _ => .bot) := fun _ => by
  have e : pt (genMark K r) 0 = ψfan K r .bot := PrimeSpectrum.ext <| by
    ext x
    change algebraMap (Sr K r) (FractionRing (Sr K r)) x = 0 ↔ x = 0
    exact (IsFractionRing.injective (Sr K r) (FractionRing (Sr K r))).eq_iff' (map_zero _)
  have h0 : (fun _ : Fin 1 => (0 : Fin 1)) = id := funext fun i => Subsingleton.elim _ _
  rw [show pt (genMark K r) _ = pt (genMark K r) 0 from congrArg _ (Subsingleton.elim _ _), e]
  exact (isoOf _ (ψfan_le K r) (ψfan_surj K r)).symm_apply_apply .bot

end Semilocal

/-! ## Real DNN posets -/

/-- The poset of a residual block (`Net(4, [(0,1),(1,2),(2,3),(1,3)])` in `scripts/fork.py`):
`0 = orig 0`, `1 = orig 1`, `2 = orig 2`, `3 = orig 3`, `4 = tang 3`. Its covers are
`1 < 0`, `2 < 1`, `1 < 4`, `3 < 4`: layer `1` lies below the two maximal layers `0` and `4`. -/
def Res := Fin 5

/-- The order of `Res` (reflexive-transitive closure of the covers). -/
def resLe : Fin 5 → Fin 5 → Bool := fun a b =>
  a == b || (a, b) ∈ [((1 : Fin 5), (0 : Fin 5)), (2, 1), (2, 0), (1, 4), (2, 4), (3, 4)]

instance : PartialOrder Res where
  le a b := resLe a b = true
  le_refl := by change ∀ a : Fin 5, resLe a a = true; decide
  le_trans := by
    change ∀ a b c : Fin 5, resLe a b = true → resLe b c = true → resLe a c = true; decide
  le_antisymm := by change ∀ a b : Fin 5, resLe a b = true → resLe b a = true → a = b; decide

instance : DecidableRel (· ≤ · : Res → Res → Prop) := fun a b =>
  inferInstanceAs (Decidable (resLe a b = true))
instance : Fintype Res := inferInstanceAs (Fintype (Fin 5))
instance : DecidableEq Res := inferInstanceAs (DecidableEq (Fin 5))

/-- The poset of an inception module (`Net(5, [(0,1),(0,2),(0,3),(1,4),(2,4),(3,4)])`):
`0..4 = orig 0..4`, `5 = tang 4`. Branches `1, 2, 3` each lie below both maximal layers `0` and `5`.
-/
def Inc := Fin 6

/-- The order table of `Inc`: reflexivity and the order relations listed. -/
def incLe : Fin 6 → Fin 6 → Bool := fun a b =>
  a == b || (a, b) ∈ [((1 : Fin 6), (0 : Fin 6)), (2, 0), (3, 0), (1, 5), (2, 5), (3, 5), (4, 5)]

instance : PartialOrder Inc where
  le a b := incLe a b = true
  le_refl := by change ∀ a : Fin 6, incLe a a = true; decide
  le_trans := by
    change ∀ a b c : Fin 6, incLe a b = true → incLe b c = true → incLe a c = true; decide
  le_antisymm := by change ∀ a b : Fin 6, incLe a b = true → incLe b a = true → a = b; decide

instance : DecidableRel (· ≤ · : Inc → Inc → Prop) := fun a b =>
  inferInstanceAs (Decidable (incLe a b = true))
instance : Fintype Inc := inferInstanceAs (Fintype (Fin 6))
instance : DecidableEq Inc := inferInstanceAs (DecidableEq (Fin 6))

/-! ### The residual block -/

/-- Step 1: a new generic point below the whole fan (D+M along the generic point of the fan). -/
noncomputable def res₁ :=
    (dvrRz (FractionRing (Sr ℚ 2))).glue (fanRz ℚ 2) (dvr_closes _) (fan_gen ℚ 2)

/-- Step 2: a new generic point below the closed point `some 1` only. -/
noncomputable def res₂ := (dvrRz ℚ).glue res₁ (dvr_closes ℚ)
  ((dvrRz (FractionRing (Sr ℚ 2))).glue_marks (fanRz ℚ 2) (dvr_closes _) (fan_gen ℚ 2)
    ((fan_closes ℚ 2).2.sel 1))

/-- The poset computed by the two gluings. -/
abbrev ResGlued := GlueP (Fin 2) (fun _ : Fin 1 => (1 : Fin 2))
  (GlueP (Fin 2) (fun _ : Fin 1 => (1 : Fin 2)) (Fan 2) (fun _ => Fan.bot))
      (fun _ => .inr (Fan.pt 1))

/-- Reading the glued poset as the residual block. -/
def resMap : ResGlued → Res
  | .inl _ => (3 : Fin 5)
  | .inr (.inl _) => (2 : Fin 5)
  | .inr (.inr .bot) => (1 : Fin 5)
  | .inr (.inr (.pt j)) => if j = 0 then (0 : Fin 5) else (4 : Fin 5)

lemma resMap_le : ∀ a b, resMap a ≤ resMap b ↔ a ≤ b := by decide

lemma resMap_surj : Function.Surjective resMap := by decide

/-- **Prop B.1 for a residual block**: the poset of a residual block is a prime spectrum. -/
theorem realizable_resblock : Spectrum.Realizable Res :=
  ⟨res₂.B, res₂.inst, ⟨res₂.φ.trans (isoOf resMap resMap_le resMap_surj)⟩⟩

/-! ### The inception module -/

/-- Step 1: a second branch below both closed points of the fan (gluing along two points). -/
noncomputable def inc₁ := (fanRz ℚ 2).glue (fanRz ℚ 2) (fan_closes ℚ 2) (fan_closes ℚ 2).2

/-- Step 2: a third branch. -/
noncomputable def inc₂ := (fanRz ℚ 2).glue inc₁ (fan_closes ℚ 2)
  ((fanRz ℚ 2).glue_marks (fanRz ℚ 2) (fan_closes ℚ 2) (fan_closes ℚ 2).2 (fan_closes ℚ 2).2)

/-- Step 3: the extra input `4`, below the second closed point only. -/
noncomputable def inc₃ := (dvrRz ℚ).glue inc₂ (dvr_closes ℚ)
  ((fanRz ℚ 2).glue_marks inc₁ (fan_closes ℚ 2)
    ((fanRz ℚ 2).glue_marks (fanRz ℚ 2) (fan_closes ℚ 2) (fan_closes ℚ 2).2 (fan_closes ℚ 2).2)
    (((fanRz ℚ 2).glue_marks (fanRz ℚ 2) (fan_closes ℚ 2) (fan_closes ℚ 2).2
        (fan_closes ℚ 2).2).sel 1))

/-- The glued poset that realizes `Inc` (`incMap`). -/
abbrev IncGlued := GlueP (Fin 2) (fun _ : Fin 1 => (1 : Fin 2))
  (GlueP (Fan 2) (fun j => Fan.pt j)
    (GlueP (Fan 2) (fun j => Fan.pt j) (Fan 2) (fun j => Fan.pt j))
    (fun j => .inr (Fan.pt j)))
  (fun _ => .inr (.inr (Fan.pt 1)))

/-- The order isomorphism from the glued poset onto `Inc` (`incMap_le`, `incMap_surj`). -/
def incMap : IncGlued → Inc
  | .inl _ => (4 : Fin 6)
  | .inr (.inl _) => (3 : Fin 6)
  | .inr (.inr (.inl _)) => (2 : Fin 6)
  | .inr (.inr (.inr .bot)) => (1 : Fin 6)
  | .inr (.inr (.inr (.pt j))) => if j = 0 then (0 : Fin 6) else (5 : Fin 6)

lemma incMap_le : ∀ a b, incMap a ≤ incMap b ↔ a ≤ b := by decide

lemma incMap_surj : Function.Surjective incMap := by decide

/-- **Prop B.1 for an inception module**: its poset is a prime spectrum. -/
theorem realizable_inception : Spectrum.Realizable Inc :=
  ⟨inc₃.B, inc₃.inst, ⟨inc₃.φ.trans (isoOf incMap incMap_le incMap_surj)⟩⟩

end Lewis
