/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.LewisDNN

/-!
# Lewis's theorem for finite posets: every finite poset is a prime spectrum

BB, App. B (Prop B.1) cites Lewis (1973) and Hochster (1969) for: *the canonical space of a DNN is
the spectrum of a commutative ring*. Here, for every finite poset (in particular the poset of any
DNN, Thm 1.2):

* `realizable_finite`: every finite poset is the prime spectrum of a commutative ring.

The proof is an induction that adds one minimal element at a time:
- removing a minimal `a` from `X` leaves `X'`;
- in `X`, `a` lies below exactly the elements above the minimal points `z₁, …, z_r` of
  `{y | a < y}`;
- so `X ≃o GlueP (Fan r) pt X' z` (`addMin_iso`).

That glued poset is realized by gluing the semilocal fan `F_r` (one generic point below `r` closed
points) onto the ring of `X'` along `z₁, …, z_r`, a fibre product over `L^r` (`Lewis.glue`). Here
`L` is a field into which all the residue fields at the `zⱼ` embed (`common_field`, a compositum).
For `r = 0` the fan is a field and the gluing is a product: an isolated point.

The invariant carried through the induction, `Pointed`, says that every prime is the kernel of a
map to a field of characteristic zero. This is what makes the common field exist.
-/

open PowerSeries Topology

namespace Lewis

/-- Every prime of the realizing ring is the kernel of a map to a field of characteristic zero. -/
def Pointed {Y : Type} [PartialOrder Y] (R : Rz Y) : Prop :=
  ∀ P : PrimeSpectrum R.B, ∃ (k : Type) (_ : Field k) (_ : CharZero k) (h : R.B →+* k),
    RingHom.ker h = P.asIdeal

/-! ## A common field for finitely many fields of characteristic zero -/

/-- The compositum: two fields of characteristic zero embed in a common one (`K₁ ⊗_ℚ K₂ / 𝔪`). -/
lemma compositum (K₁ K₂ : Type) [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂] :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L), Nonempty (K₁ →+* L) ∧ Nonempty (K₂ →+* L) := by
  have : Nontrivial (TensorProduct ℚ K₁ K₂) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℚ K₁ K₂
      (algebraMap ℚ K₁).injective (algebraMap ℚ K₂).injective
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (TensorProduct ℚ K₁ K₂)
  let := Ideal.Quotient.field I
  have : CharZero (TensorProduct ℚ K₁ K₂ ⧸ I) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (TensorProduct ℚ K₁ K₂ ⧸ I)).injective
  exact ⟨_, inferInstance, inferInstance,
    ⟨(Ideal.Quotient.mk I).comp Algebra.TensorProduct.includeLeftRingHom⟩,
    ⟨(Ideal.Quotient.mk I).comp (Algebra.TensorProduct.includeRight : K₂ →ₐ[ℚ] _).toRingHom⟩⟩

/-- Finitely many fields of characteristic zero embed in a common one. -/
lemma common_field : ∀ (r : ℕ) (k : Fin r → Type) [∀ j, Field (k j)] [∀ j, CharZero (k j)],
    ∃ (L : Type) (_ : Field L) (_ : CharZero L), ∀ j, Nonempty (k j →+* L)
  | 0, _, _, _ => ⟨ℚ, inferInstance, inferInstance, fun j => j.elim0⟩
  | r + 1, k, _, _ => by
    obtain ⟨L', _, _, hL'⟩ := common_field r (fun j => k j.succ)
    obtain ⟨L, _, _, ⟨e₁⟩, ⟨e₂⟩⟩ := compositum L' (k 0)
    refine ⟨L, inferInstance, inferInstance, fun j => ?_⟩
    refine Fin.cases ⟨e₂⟩ (fun i => ?_) j
    obtain ⟨f⟩ := hL' i
    exact ⟨e₁.comp f⟩

/-! ## The pieces are pointed, and gluing preserves pointedness -/

lemma pointed_glue {X Y : Type} [PartialOrder X] [PartialOrder Y] {k : Type} [Field k] {r : ℕ}
    (RA : Rz X) (RB : Rz Y) {m : Fin r → X} {z : Fin r → Y}
    {f : RA.B →+* (Fin r → k)} {g : RB.B →+* (Fin r → k)} (hf : RA.Closes f m) (hg : RB.Marks g z)
    (hA : Pointed RA) (hB : Pointed RB) : Pointed (RA.glue RB hf hg) := by
  intro P
  obtain ⟨a, rfl⟩ := ψG_surj hf.1 P
  rcases a with Q | q
  · obtain ⟨K, _, _, h, hh⟩ := hA Q.1
    exact ⟨K, inferInstance, inferInstance, h.comp (p₁ f g), by
      rw [← RingHom.comap_ker, hh]; rfl⟩
  · obtain ⟨K, _, _, h, hh⟩ := hB q
    exact ⟨K, inferInstance, inferInstance, h.comp (p₂ f g), by
      rw [← RingHom.comap_ker, hh]; rfl⟩

section Fan

variable (K : Type) [Field K] [CharZero K] (r : ℕ) [NeZero r]

lemma charZero_frac : CharZero (FractionRing (Sr K r)) := by
  refine charZero_of_injective_ringHom (f := (algebraMap (Sr K r) (FractionRing (Sr K r))).comp
    ((algebraMap (Polynomial K) (Sr K r)).comp Polynomial.C)) ?_
  rw [RingHom.coe_comp, RingHom.coe_comp]
  exact (IsFractionRing.injective (Sr K r) (FractionRing (Sr K r))).comp
    ((IsLocalization.injective (Sr K r) (Mr_le K r)).comp Polynomial.C_injective)

lemma pointed_fan : Pointed (fanRz K r) := by
  intro P
  obtain ⟨a, rfl⟩ := ψfan_surj K r P
  rcases a with _ | j
  · have := charZero_frac K r
    exact ⟨FractionRing (Sr K r), inferInstance, inferInstance,
      algebraMap (Sr K r) (FractionRing (Sr K r)), by
        refine Ideal.ext fun x => ?_
        rw [RingHom.mem_ker]
        exact ((IsFractionRing.injective (Sr K r) (FractionRing (Sr K r))).eq_iff'
            (map_zero _)).trans
          Ideal.mem_bot.symm⟩
  · exact ⟨K, inferInstance, inferInstance, (Pi.evalRingHom (fun _ => K) j).comp (ρ K r), rfl⟩

end Fan

/-- A field is a point: `Fan 0`. -/
@[reducible] noncomputable def pointRz (K : Type) [Field K] : Rz (Fan 0) where
  B := K
  inst := inferInstance
  φ := { toFun := fun _ => .bot
         invFun := fun _ => ⟨⊥, Ideal.isPrime_bot⟩
         left_inv := fun P => PrimeSpectrum.ext (Ideal.eq_bot_of_prime P.asIdeal).symm
         right_inv := fun a => by cases a with | bot => rfl | pt j => exact j.elim0
         map_rel_iff' := fun {P Q} => by
           rw [show P = Q from PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans
             (Ideal.eq_bot_of_prime _).symm)]
           exact iff_of_true le_rfl le_rfl }

/-- The unique map to `K^0`. -/
def toZero (B K : Type) [CommRing B] [CommRing K] : B →+* (Fin 0 → K) where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

lemma point_closes (K : Type) [Field K] : (pointRz K).Closes (toZero K K) (fun j => .pt j) :=
  ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun j => j.elim0⟩

lemma pointed_point (K : Type) [Field K] [CharZero K] : Pointed (pointRz K) := fun _ =>
  ⟨K, inferInstance, inferInstance, RingHom.id K,
    (RingHom.ker_coe_equiv (RingEquiv.refl K)).trans (Ideal.eq_bot_of_prime _).symm⟩

/-! ## One step: adding a minimal element -/

/-- Gluing a fan below the points `z` of a pointed realization gives a pointed realization. -/
theorem step {Y : Type} [PartialOrder Y] (R : Rz Y) (hR : Pointed R) {r : ℕ} (z : Fin r → Y) :
    ∃ R' : Rz (GlueP (Fan r) (fun j => Fan.pt j) Y z), Pointed R' := by
  -- a common field for the residue fields at the `zⱼ`
  choose k hk hc h hker using fun j => hR (R.φ.symm (z j))
  obtain ⟨L, _, _, he⟩ := common_field r k
  have e : ∀ j, k j →+* L := fun j => (he j).some
  let g : R.B →+* (Fin r → L) := RingHom.pi fun j => (e j).comp (h j)
  have hg : R.Marks g z := fun j => by
    have : pt g j = R.φ.symm (z j) := PrimeSpectrum.ext <| Ideal.ext fun x => by
      change e j (h j x) = 0 ↔ x ∈ (R.φ.symm (z j)).asIdeal
      rw [← hker j, RingHom.mem_ker]
      exact (e j).injective.eq_iff' (map_zero _)
    rw [this, OrderIso.apply_symm_apply]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨(pointRz L).glue R (point_closes L) hg,
      pointed_glue _ _ _ _ (pointed_point L) hR⟩
  · have : NeZero r := ⟨hr.ne'⟩
    exact ⟨(fanRz L r).glue R (fan_closes L r) hg,
      pointed_glue _ _ _ _ (pointed_fan L r) hR⟩

/-- In `X`, a minimal `a` lies below exactly the elements above the minimal points of `{y | a < y}`:
`X ≃o GlueP (Fan r) pt X' z`. -/
noncomputable def addMin_iso {X : Type} [PartialOrder X] [Finite X] (a : X)
    (ha : ∀ b, b ≤ a → a ≤ b) {r : ℕ} (e : Fin r ≃ {y : {x : X // x ≠ a} //
      a < y.1 ∧ ∀ y' : {x : X // x ≠ a}, a < y'.1 → y'.1 ≤ y.1 → y.1 ≤ y'.1}) :
    GlueP (Fan r) (fun j => Fan.pt j) {x : X // x ≠ a} (fun j => (e j).1) ≃o X :=
  isoOf (fun
    | .inl _ => a
    | .inr y => y.1)
    (by
      have hbot : ∀ u : {x : Fan r // ∀ j, x ≠ Fan.pt j}, u.1 = .bot := fun u => by
        rcases u with ⟨_ | j, hu⟩
        · rfl
        · exact (hu j rfl).elim
      intro u v
      rcases u with u | y <;> rcases v with v | w
      · exact iff_of_true le_rfl (show u.1 ≤ v.1 by rw [hbot u]; trivial)
      · change a ≤ w.1 ↔ ∃ j, u.1 ≤ Fan.pt j ∧ (e j).1 ≤ w
        constructor
        · intro hay
          have hlt : a < w.1 := lt_of_le_of_ne hay (Ne.symm w.2)
          obtain ⟨b, hby, hb⟩ := exists_minimal_le_of_wellFoundedLT
            (fun w' : {x : X // x ≠ a} => a < w'.1) w hlt
          refine ⟨e.symm ⟨b, hb.1, fun w' h₁ h₂ => hb.2 h₁ h₂⟩, by rw [hbot u]; trivial, ?_⟩
          rw [e.apply_symm_apply]; exact hby
        · rintro ⟨j, -, hj⟩
          exact (e j).2.1.le.trans hj
      · refine iff_of_false (fun h => y.2 (le_antisymm h (ha _ h))) (fun h => (h : False))
      · exact Iff.rfl)
    (by
      intro x
      by_cases hx : x = a
      · exact ⟨.inl ⟨.bot, fun j h => by cases h⟩, hx.symm⟩
      · exact ⟨.inr ⟨x, hx⟩, rfl⟩)

/-! ## The theorem -/

/-- **Lewis's theorem for finite posets** (with the invariant): every finite poset has a pointed
realization. -/
theorem exists_pointed : ∀ (n : ℕ) (X : Type) [PartialOrder X] [Fintype X], Fintype.card X = n →
    ∃ R : Rz X, Pointed R
  | 0, X, _, _, hX => by
    have : IsEmpty X := Fintype.card_eq_zero_iff.1 hX
    refine ⟨⟨Unit, inferInstance, ?_⟩, fun P => isEmptyElim P⟩
    exact { toEquiv := Equiv.equivOfIsEmpty _ _, map_rel_iff' := fun {a} => isEmptyElim a }
  | n + 1, X, _, _, hX => by
    classical
    have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨a, ha⟩ :=
        exists_minimal_of_wellFoundedLT (fun _ : X => True) ⟨Classical.arbitrary X, trivial⟩
    have ha' : ∀ b, b ≤ a → a ≤ b := fun b hb => ha.2 trivial hb
    obtain ⟨R', hR'⟩ := exists_pointed n {x : X // x ≠ a} (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
    let Z := {y : {x : X // x ≠ a} //
      a < y.1 ∧ ∀ y' : {x : X // x ≠ a}, a < y'.1 → y'.1 ≤ y.1 → y.1 ≤ y'.1}
    let e : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
    obtain ⟨R'', hR''⟩ := step R' hR' (fun j => (e j).1)
    exact ⟨⟨R''.B, R''.inst, R''.φ.trans (addMin_iso a ha' e)⟩, hR''⟩

/-- **Prop B.1 (Lewis 1973, Hochster 1969) for every finite poset**: every finite poset, in
particular the poset of any DNN, is the prime spectrum of a commutative ring. -/
theorem realizable_finite (X : Type) [PartialOrder X] [Finite X] : Spectrum.Realizable X := by
  have := Fintype.ofFinite X
  obtain ⟨R, -⟩ := exists_pointed _ X rfl
  exact ⟨R.B, R.inst, ⟨R.φ⟩⟩

/-! ## The topological statement -/

/-- An order isomorphism `Spec R ≃o X` with `X` finite is a homeomorphism onto `X` with its lower
Alexandrov topology (open sets = lower sets, BB p. 121). -/
noncomputable def specHomeomorph {R X : Type} [CommRing R] [PartialOrder X] [Finite X]
    (φ : PrimeSpectrum R ≃o X) : PrimeSpectrum R ≃ₜ WithLowerSet X := by
  have : Finite (PrimeSpectrum R) := Finite.of_equiv _ φ.toEquiv.symm
  refine
    { toEquiv := φ.toEquiv.trans WithLowerSet.toLowerSet
      continuous_toFun := ⟨fun s hs => ?_⟩
      continuous_invFun := ⟨fun U hU => ?_⟩ }
  · rw [Topology.IsLowerSet.isOpen_iff_isLowerSet] at hs
    rw [isOpen_iff_forall_specializes]
    intro x y hxy hy
    exact hs (show φ x ≤ φ y from φ.monotone ((PrimeSpectrum.le_iff_specializes x y).2 hxy)) hy
  · rw [Topology.IsLowerSet.isOpen_iff_isLowerSet]
    rw [isOpen_iff_forall_specializes] at hU
    intro a b hab hb
    exact hU _ _ ((PrimeSpectrum.le_iff_specializes _ _).1
      (φ.symm.monotone (show WithLowerSet.ofLowerSet b ≤ WithLowerSet.ofLowerSet a from hab))) hb

/-- **Prop B.1, as stated** (p. 126): the canonical (sober, Alexandrov) topological space of a
finite poset, in particular of a DNN, is homeomorphic to the Zariski spectrum of a commutative ring.
-/
theorem prop_B_1_top (X : Type) [PartialOrder X] [Finite X] :
    ∃ (R : Type) (_ : CommRing R), Nonempty (PrimeSpectrum R ≃ₜ WithLowerSet X) := by
  obtain ⟨R, _, ⟨φ⟩⟩ := realizable_finite X
  exact ⟨R, inferInstance, ⟨specHomeomorph φ⟩⟩

end Lewis
