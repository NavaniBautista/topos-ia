/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Spectrum

/-!
# Belfiore–Bennequin, Appendix B (Prop B.1, Examples II–III): gluing spectra by fibre products

Prop B.1 says the poset of a DNN is the spectrum of a fibre product of local rings over fields
(Lewis 1973). The two gluing operations it names are formalized here as theorems about prime spectra
of fibre products `A ×_k B = {(a, b) | f a = g b}`, with elementary proofs.

* `dm` (*gluing along a generic point*, the construction of Examples II–III, eq. (38)):
  - `V` local with residue map `g : V → k` onto a field;
  - `ι : D ↪ k` an injective map.
  Then `Spec(V ×_k D) ≃o (Spec V ∖ {𝔪}) ⊕ₗ Spec D`. Every prime of `V` other than `𝔪` lies below
  every prime of `D`, and the generic point of `D` takes the place of `𝔪`.
* `wedge` (*joining maximal points*): `A, B` local with residue maps `f, g` onto the same field `k`.
  Then `Spec(A ×_k B) ≃o WithTop ((Spec A ∖ {𝔪_A}) ⊕ (Spec B ∖ {𝔪_B}))`: the two closed points are
  identified.
* `chain` (**Example III**, eq. (40)–(41)): for every `n` there is a domain whose spectrum is the
  chain with `n + 1` elements (iterating `dm` with `V = Frac(D)[[y]]`, exactly the paper's
  `D = A ×_{K((x))} K((x)){y}` of Example II).
* `confluence`: `Spec(ℚ[[x]] ×_ℚ ℚ[[y]])` is the confluence `{β₁, β₂ < α}` of Lemma 2.6 (p. 39).
  In a DNN, `α` is an input (or a tank) and `β₁, β₂` are outputs (or tips). It is not a chain.

Key facts in the proofs:
- `dm`: if `P` is a prime of `V ×_k D` missing some `s ∈ 𝔪`, then `{v | (s v, 0) ∈ P}` is the
  unique prime of `V` above it.
- `wedge`: `ker π_A · ker π_B = 0`, so every prime contains one of the two kernels.
-/

open IsLocalRing

namespace Lewis

/-- The fibre product `A ×_k B = {(a, b) | f a = g b}` as a subring of `A × B`. -/
abbrev pb {A B k : Type} [CommRing A] [CommRing B] [CommRing k] (f : A →+* k) (g : B →+* k) :
    Subring (A × B) :=
  (f.comp (RingHom.fst A B)).eqLocus (g.comp (RingHom.snd A B))

section Basic

variable {A B k : Type} [CommRing A] [CommRing B] [CommRing k] (f : A →+* k) (g : B →+* k)

lemma mem_pb {x : A × B} : x ∈ pb f g ↔ f x.1 = g x.2 := Iff.rfl

lemma pb_eq (x : pb f g) : f x.1.1 = g x.1.2 := x.2

/-- First projection. -/
def p₁ : pb f g →+* A := (RingHom.fst A B).comp (pb f g).subtype

/-- Second projection. -/
def p₂ : pb f g →+* B := (RingHom.snd A B).comp (pb f g).subtype

lemma p₁_surj (hg : Function.Surjective g) : Function.Surjective (p₁ f g) := fun a => by
  obtain ⟨b, hb⟩ := hg (f a)
  exact ⟨⟨(a, b), hb.symm⟩, rfl⟩

lemma p₂_surj (hf : Function.Surjective f) : Function.Surjective (p₂ f g) := fun b => by
  obtain ⟨a, ha⟩ := hf (g b)
  exact ⟨⟨(a, b), ha⟩, rfl⟩

end Basic

/-- An order isomorphism from an order-reflecting surjection. -/
noncomputable def isoOf {α β : Type} [PartialOrder α] [PartialOrder β] (ψ : α → β)
    (hle : ∀ a b, ψ a ≤ ψ b ↔ a ≤ b) (hs : Function.Surjective ψ) : α ≃o β :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff ψ hle) hs

/-- The primes of `V` other than the closed point `ker g`. -/
abbrev Punct {V k : Type} [CommRing V] [CommRing k] (g : V →+* k) :=
  {Q : PrimeSpectrum V // Q.asIdeal ≠ RingHom.ker g}

lemma exists_not_mem {V k : Type} [CommRing V] [CommRing k] {g : V →+* k}
    (hloc : ∀ Q : PrimeSpectrum V, Q.asIdeal ≤ RingHom.ker g) (Q : Punct g) :
    ∃ s ∈ RingHom.ker g, s ∉ Q.1.asIdeal := by
  by_contra h
  exact Q.2 (le_antisymm (hloc Q.1) fun s hs => by_contra fun hs' => h ⟨s, hs, hs'⟩)

lemma comap_mono' {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {p q : PrimeSpectrum S}
    (h : p ≤ q) : PrimeSpectrum.comap φ p ≤ PrimeSpectrum.comap φ q := fun _ hx => h hx

lemma comap_surj_le {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Surjective φ) (p q : PrimeSpectrum S) :
    PrimeSpectrum.comap φ p ≤ PrimeSpectrum.comap φ q ↔ p ≤ q := by
  rw [← PrimeSpectrum.asIdeal_le_asIdeal, ← PrimeSpectrum.asIdeal_le_asIdeal]
  exact Ideal.comap_le_comap_iff_of_surjective φ hφ _ _

/-- Every prime containing the kernel of a surjection comes from the target. -/
lemma comap_of_ker_le {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Surjective φ) (P : PrimeSpectrum R) (h : RingHom.ker φ ≤ P.asIdeal) :
    ∃ q : PrimeSpectrum S, PrimeSpectrum.comap φ q = P := by
  have := P.isPrime
  refine ⟨⟨_, Ideal.map_isPrime_of_surjective hφ h⟩, PrimeSpectrum.ext ?_⟩
  change Ideal.comap φ (Ideal.map φ P.asIdeal) = P.asIdeal
  rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
  exact sup_eq_left.2 h

/-! ## Gluing along a generic point (Examples II–III) -/

section DM

variable {V D k : Type} [CommRing V] [CommRing D] [Field k] {g : V →+* k} {ι : D →+* k}
  (hg : Function.Surjective g) (hloc : ∀ Q : PrimeSpectrum V, Q.asIdeal ≤ RingHom.ker g)
  (hι : Function.Injective ι)

/-- `(s v, 0) ∈ V ×_k D` for `s ∈ 𝔪`. -/
def lift {s : V} (hs : s ∈ RingHom.ker g) (v : V) : pb g ι :=
  ⟨(s * v, 0), by
    change g (s * v) = ι 0
    rw [map_mul, RingHom.mem_ker.1 hs, zero_mul, map_zero]⟩

lemma lift_mul {s : V} (hs : s ∈ RingHom.ker g) (v w : V) :
    lift (ι := ι) hs v * lift hs w = lift hs 1 * lift hs (v * w) :=
  Subtype.ext (Prod.ext (by simp only [lift, Subring.coe_mul, Prod.fst_mul]; ring)
    (by simp [lift]))

lemma lift_one_mul {s : V} (hs : s ∈ RingHom.ker g) (x : pb g ι) :
    lift hs 1 * x = lift hs x.1.1 :=
  Subtype.ext (Prod.ext (by simp [lift]) (by simp [lift]))

/-- The map `(Spec V ∖ 𝔪) ⊕ Spec D → Spec (V ×_k D)`. -/
def ψdm : Punct g ⊕ PrimeSpectrum D → PrimeSpectrum (pb g ι)
  | .inl Q => PrimeSpectrum.comap (p₁ g ι) Q.1
  | .inr p => PrimeSpectrum.comap (p₂ g ι) p

include hloc in
lemma U_le_U (Q₁ Q₂ : Punct g) :
    ψdm (ι := ι) (.inl Q₁) ≤ ψdm (.inl Q₂) ↔ Q₁ ≤ Q₂ := by
  refine ⟨fun h v hv => ?_, fun h => comap_mono' _ h⟩
  obtain ⟨s, hs, hs₂⟩ := exists_not_mem hloc Q₂
  have h' : lift (ι := ι) hs v ∈ (ψdm (ι := ι) (.inl Q₂)).asIdeal :=
    h (show s * v ∈ Q₁.1.asIdeal from Q₁.1.asIdeal.mul_mem_left s hv)
  exact (Q₂.1.isPrime.mem_or_mem (show s * v ∈ Q₂.1.asIdeal from h')).resolve_left hs₂

include hloc hι in
lemma U_le_Z (Q : Punct g) (p : PrimeSpectrum D) : ψdm (ι := ι) (.inl Q) ≤ ψdm (.inr p) := by
  intro x hx
  have h1 : g x.1.1 = 0 := RingHom.mem_ker.1 (hloc Q.1 hx)
  have h2 : x.1.2 = 0 := hι ((x.2.symm.trans h1).trans (map_zero ι).symm)
  change x.1.2 ∈ p.asIdeal
  rw [h2]; exact p.asIdeal.zero_mem

include hloc in
lemma not_Z_le_U (Q : Punct g) (p : PrimeSpectrum D) : ¬ ψdm (ι := ι) (.inr p) ≤ ψdm (.inl Q) := by
  intro h
  obtain ⟨s, hs, hs₂⟩ := exists_not_mem hloc Q
  have h' : lift (ι := ι) hs 1 ∈ (ψdm (ι := ι) (.inl Q)).asIdeal :=
    h (show (0 : D) ∈ p.asIdeal from p.asIdeal.zero_mem)
  exact hs₂ (by simpa using (show s * 1 ∈ Q.1.asIdeal from h'))

include hloc hι hg in
lemma ψdm_le (a b : Punct g ⊕ₗ PrimeSpectrum D) :
    ψdm (ι := ι) (ofLex a) ≤ ψdm (ofLex b) ↔ a ≤ b := by
  rcases a with (Q₁ | p₁) <;> rcases b with (Q₂ | p₂)
  · exact (U_le_U hloc Q₁ Q₂).trans Sum.Lex.inl_le_inl_iff.symm
  · exact iff_of_true (U_le_Z hloc hι Q₁ p₂) (Sum.Lex.inl_le_inr _ _)
  · exact iff_of_false (not_Z_le_U hloc Q₂ p₁) Sum.Lex.not_inr_le_inl
  · exact (comap_surj_le (p₂_surj g ι hg) _ _).trans Sum.Lex.inr_le_inr_iff.symm

include hg in
lemma ψdm_surj : Function.Surjective (ψdm (ι := ι) ∘ ofLex : Punct g ⊕ₗ PrimeSpectrum D → _) := by
  intro P
  by_cases h : RingHom.ker (p₂ g ι) ≤ P.asIdeal
  · obtain ⟨p, rfl⟩ := comap_of_ker_le (p₂_surj g ι hg) P h
    exact ⟨toLex (.inr p), rfl⟩
  -- a prime missing some `s ∈ 𝔪`
  obtain ⟨x, hx, hxP⟩ := Set.not_subset.1 h
  have hx2 : x.1.2 = 0 := RingHom.mem_ker.1 hx
  have hs : x.1.1 ∈ RingHom.ker g := RingHom.mem_ker.2 ((pb_eq g ι x).trans (by rw [hx2, map_zero]))
  set s := x.1.1
  have hx' : x = lift (ι := ι) hs 1 := Subtype.ext (Prod.ext (mul_one s).symm hx2)
  have := P.isPrime
  let Q : Ideal V :=
    { carrier := {v | lift (ι := ι) hs v ∈ P.asIdeal}
      add_mem' := fun {v w} hv hw => by
        have : lift (ι := ι) hs (v + w) = lift hs v + lift hs w :=
          Subtype.ext (Prod.ext (mul_add _ _ _) (add_zero 0).symm)
        change lift hs (v + w) ∈ P.asIdeal
        rw [this]; exact P.asIdeal.add_mem hv hw
      zero_mem' := by
        have : lift (ι := ι) hs 0 = 0 := Subtype.ext (Prod.ext (mul_zero _) rfl)
        change lift hs 0 ∈ P.asIdeal
        rw [this]; exact P.asIdeal.zero_mem
      smul_mem' := fun a v hv => by
        have e := lift_mul (ι := ι) hs a v
        have : lift (ι := ι) hs 1 * lift hs (a * v) ∈ P.asIdeal :=
          e ▸ P.asIdeal.mul_mem_left _ hv
        exact (P.isPrime.mem_or_mem this).resolve_left (hx' ▸ hxP) }
  have hQ : Q.IsPrime := by
    refine ⟨fun htop => hxP ?_, fun {v w} hvw => ?_⟩
    · have : (1 : V) ∈ Q := htop ▸ Submodule.mem_top
      exact hx' ▸ this
    · have : lift (ι := ι) hs v * lift hs w ∈ P.asIdeal := by
        rw [lift_mul]; exact P.asIdeal.mul_mem_left _ hvw
      exact P.isPrime.mem_or_mem this
  have hsQ : s ∉ Q := fun hsQ => hxP <| by
    have e : lift (ι := ι) hs s = lift hs 1 * lift hs 1 :=
      Subtype.ext (Prod.ext (by simp [lift]) (by simp [lift]))
    have : lift (ι := ι) hs 1 * lift hs 1 ∈ P.asIdeal := e ▸ hsQ
    exact hx' ▸ (P.isPrime.mem_or_mem this).elim id id
  refine ⟨toLex (.inl ⟨⟨Q, hQ⟩, fun he => hsQ (by rw [show Q = RingHom.ker g from he]; exact hs)⟩),
    PrimeSpectrum.ext ?_⟩
  ext y
  change lift (ι := ι) hs y.1.1 ∈ P.asIdeal ↔ y ∈ P.asIdeal
  rw [← lift_one_mul hs y, ← hx']
  exact ⟨fun h => (P.isPrime.mem_or_mem h).resolve_left hxP,
    fun h => P.asIdeal.mul_mem_left _ h⟩

/-- **Gluing along a generic point** (BB App. B, Examples II–III): for `V` local with residue map
`g : V ↠ k` and `ι : D ↪ k`, `Spec(V ×_k D) ≃o (Spec V ∖ {𝔪}) ⊕ₗ Spec D`. -/
noncomputable def dm : PrimeSpectrum (pb g ι) ≃o Punct g ⊕ₗ PrimeSpectrum D :=
  (isoOf _ (ψdm_le hg hloc hι) (ψdm_surj hg)).symm

include hι in
/-- `V ×_k D ⊆ V` when `ι` is injective (so it is a domain if `V` is). -/
lemma p₁_inj : Function.Injective (p₁ g ι) := by
  intro x y h
  refine Subtype.ext (Prod.ext h (hι ?_))
  rw [← pb_eq g ι x, ← pb_eq g ι y]; exact congrArg g h

end DM

/-! ## Joining maximal points -/

section Wedge

variable {A B k : Type} [CommRing A] [CommRing B] [Field k] {f : A →+* k} {g : B →+* k}
  (hf : Function.Surjective f) (hg : Function.Surjective g)
  (hA : ∀ Q : PrimeSpectrum A, Q.asIdeal ≤ RingHom.ker f)
  (hB : ∀ Q : PrimeSpectrum B, Q.asIdeal ≤ RingHom.ker g)

/-- The closed point `ker f` of `Spec A`. -/
def closedPt (f : A →+* k) : PrimeSpectrum A := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩

/-- The map `WithTop ((Spec A ∖ 𝔪) ⊕ (Spec B ∖ 𝔪)) → Spec (A ×_k B)`. -/
def ψw : WithTop (Punct f ⊕ Punct g) → PrimeSpectrum (pb f g)
  | none => PrimeSpectrum.comap (p₁ f g) (closedPt f)
  | some (.inl Q) => PrimeSpectrum.comap (p₁ f g) Q.1
  | some (.inr Q) => PrimeSpectrum.comap (p₂ f g) Q.1

include hB in
lemma not_le_cross₁ (Q : PrimeSpectrum A) (Q' : Punct g) :
    ¬ PrimeSpectrum.comap (p₁ f g) Q ≤ PrimeSpectrum.comap (p₂ f g) Q'.1 := by
  intro h
  obtain ⟨b, hb, hbQ⟩ := exists_not_mem hB Q'
  have hmem : ((0, b) : A × B) ∈ pb f g := by
    change f 0 = g b; rw [RingHom.mem_ker.1 hb, map_zero]
  exact hbQ (h (x := ⟨(0, b), hmem⟩) (show (0 : A) ∈ Q.asIdeal from Q.asIdeal.zero_mem))

include hA in
lemma not_le_cross₂ (Q : Punct f) (Q' : PrimeSpectrum B) :
    ¬ PrimeSpectrum.comap (p₂ f g) Q' ≤ PrimeSpectrum.comap (p₁ f g) Q.1 := by
  intro h
  obtain ⟨a, ha, haQ⟩ := exists_not_mem hA Q
  have hmem : ((a, 0) : A × B) ∈ pb f g := by
    change f a = g 0; rw [RingHom.mem_ker.1 ha, map_zero]
  exact haQ (h (x := ⟨(a, 0), hmem⟩) (show (0 : B) ∈ Q'.asIdeal from Q'.asIdeal.zero_mem))

lemma closed_eq :
    PrimeSpectrum.comap (p₂ f g) (closedPt g) = PrimeSpectrum.comap (p₁ f g) (closedPt f) :=
  PrimeSpectrum.ext <| Ideal.ext fun y => by
    change g y.1.2 = 0 ↔ f y.1.1 = 0
    rw [← pb_eq f g y]

include hA hB in
lemma le_closed : ∀ a, ψw (f := f) (g := g) a ≤ ψw ⊤
  | none => le_rfl
  | some (.inl Q) => comap_mono' _ (hA Q.1)
  | some (.inr Q) => by
      change PrimeSpectrum.comap (p₂ f g) Q.1 ≤ PrimeSpectrum.comap (p₁ f g) (closedPt f)
      rw [← closed_eq]; exact comap_mono' _ (hB Q.1)

include hf hg hA hB in
lemma ψw_le (a b : WithTop (Punct f ⊕ Punct g)) : ψw a ≤ ψw b ↔ a ≤ b := by
  induction a using WithTop.recTopCoe with
  | top =>
    induction b using WithTop.recTopCoe with
    | top => exact iff_of_true le_rfl le_rfl
    | coe b =>
      rcases b with Q₂ | Q₂
      · refine iff_of_false (fun h => Q₂.2 (le_antisymm (hA Q₂.1) ?_)) (WithTop.not_top_le_coe _)
        exact (comap_surj_le (p₁_surj f g hg) _ _).1 h
      · exact iff_of_false (not_le_cross₁ hB _ Q₂) (WithTop.not_top_le_coe _)
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact iff_of_true (le_closed hA hB _) le_top
    | coe b =>
      rw [WithTop.coe_le_coe]
      rcases a with Q₁ | Q₁ <;> rcases b with Q₂ | Q₂
      · exact (comap_surj_le (p₁_surj f g hg) _ _).trans
          (Subtype.coe_le_coe.trans Sum.inl_le_inl_iff.symm)
      · exact iff_of_false (not_le_cross₁ hB _ Q₂) Sum.not_inl_le_inr
      · exact iff_of_false (not_le_cross₂ hA Q₂ _) Sum.not_inr_le_inl
      · exact (comap_surj_le (p₂_surj f g hf) _ _).trans
          (Subtype.coe_le_coe.trans Sum.inr_le_inr_iff.symm)

include hf hg in
lemma ψw_surj : Function.Surjective (ψw (f := f) (g := g)) := by
  intro P
  have := P.isPrime
  by_cases h₁ : RingHom.ker (p₁ f g) ≤ P.asIdeal
  · obtain ⟨q, rfl⟩ := comap_of_ker_le (p₁_surj f g hg) P h₁
    by_cases hq : q.asIdeal = RingHom.ker f
    · exact ⟨⊤, show PrimeSpectrum.comap (p₁ f g) (closedPt f) = _ from
        congrArg (PrimeSpectrum.comap (p₁ f g)) (PrimeSpectrum.ext hq.symm)⟩
    · exact ⟨some (.inl ⟨q, hq⟩), rfl⟩
  by_cases h₂ : RingHom.ker (p₂ f g) ≤ P.asIdeal
  · obtain ⟨q, rfl⟩ := comap_of_ker_le (p₂_surj f g hf) P h₂
    by_cases hq : q.asIdeal = RingHom.ker g
    · exact ⟨⊤,
        show PrimeSpectrum.comap (p₁ f g) (closedPt f) = _ from (closed_eq (f := f)).symm.trans
        (congrArg (PrimeSpectrum.comap (p₂ f g)) (PrimeSpectrum.ext hq.symm))⟩
    · exact ⟨some (.inr ⟨q, hq⟩), rfl⟩
  exfalso
  obtain ⟨x, hx, hxP⟩ := Set.not_subset.1 h₁
  obtain ⟨y, hy, hyP⟩ := Set.not_subset.1 h₂
  have : x * y = 0 := Subtype.ext (Prod.ext
    (by simp [show x.1.1 = 0 from RingHom.mem_ker.1 hx])
    (by simp [show y.1.2 = 0 from RingHom.mem_ker.1 hy]))
  exact ((Ideal.IsPrime.mem_or_mem ‹_› (this ▸ P.asIdeal.zero_mem)).elim hxP hyP)

/-- **Joining maximal points** (BB App. B, Lewis): for `A, B` local with residue maps `f, g` onto
the same field `k`, `Spec(A ×_k B) ≃o WithTop ((Spec A ∖ 𝔪_A) ⊕ (Spec B ∖ 𝔪_B))`. -/
noncomputable def wedge : PrimeSpectrum (pb f g) ≃o WithTop (Punct f ⊕ Punct g) :=
  (isoOf _ (ψw_le hf hg hA hB) (ψw_surj hf hg)).symm

include hf hg hA hB in
/-- `A ×_k B` is again local, with residue map `f ∘ π_A` onto `k`. -/
lemma wedge_local : Function.Surjective (f.comp (p₁ f g)) ∧
    ∀ P : PrimeSpectrum (pb f g), P.asIdeal ≤ RingHom.ker (f.comp (p₁ f g)) := by
  refine ⟨hf.comp (p₁_surj f g hg), fun P => ?_⟩
  obtain ⟨a, rfl⟩ := ψw_surj hf hg P
  exact le_closed hA hB a

end Wedge

/-! ## Examples II–III: chains, and a confluence -/

section Examples

open PowerSeries

variable (K : Type) [Field K]

lemma ps_surj : Function.Surjective (constantCoeff : K⟦X⟧ →+* K) := fun a => ⟨C a, by simp⟩

lemma ps_loc : ∀ Q : PrimeSpectrum K⟦X⟧, Q.asIdeal ≤ RingHom.ker (constantCoeff : K⟦X⟧ →+* K) :=
  fun Q => by
    rw [ker_eq_maximalIdeal _ (ps_surj K)]
    exact le_maximalIdeal Q.isPrime.ne_top

lemma ps_ker_ne_bot : RingHom.ker (constantCoeff : K⟦X⟧ →+* K) ≠ ⊥ := by
  rw [ker_eq_maximalIdeal _ (ps_surj K)]
  exact IsDiscreteValuationRing.not_a_field _

/-- In `K[[y]]` the only prime other than the closed point is `0`. -/
lemma ps_punct (Q : Punct (constantCoeff : K⟦X⟧ →+* K)) : Q.1.asIdeal = ⊥ := by
  by_contra hQ
  obtain ⟨P, -, hP⟩ := ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime _).1
    (inferInstance : IsDiscreteValuationRing K⟦X⟧)).2
  have h1 := hP Q.1.asIdeal ⟨hQ, Q.1.isPrime⟩
  have h2 := hP (RingHom.ker (constantCoeff : K⟦X⟧ →+* K)) ⟨ps_ker_ne_bot K, RingHom.ker_isPrime _⟩
  exact Q.2 (h1.trans h2.symm)

/-- `Spec K[[y]] ∖ {𝔪}` is a single point. -/
noncomputable def punctUnit : Punct (constantCoeff : K⟦X⟧ →+* K) ≃o Unit where
  toFun _ := ()
  invFun _ := ⟨⟨⊥, Ideal.isPrime_bot⟩, (ps_ker_ne_bot K).symm⟩
  left_inv Q := Subtype.ext (PrimeSpectrum.ext (ps_punct K Q).symm)
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    have : a = b := Subtype.ext (PrimeSpectrum.ext ((ps_punct K a).trans (ps_punct K b).symm))
    subst this
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- Adding a bottom to a finite chain. -/
noncomputable def unitLexFin (n : ℕ) : Unit ⊕ₗ Fin (n + 1) ≃o Fin (n + 2) :=
  StrictMono.orderIsoOfSurjective
      (fun x => Sum.elim (fun _ => (0 : Fin (n + 2))) Fin.succ (ofLex x))
    (by
      intro a b hab
      rcases a with u | i <;> rcases b with v | j
      · exact absurd (Sum.Lex.inl_lt_inl_iff.1 hab) (lt_irrefl _)
      · exact Fin.succ_pos _
      · exact absurd hab.le Sum.Lex.not_inr_le_inl
      · exact Fin.succ_lt_succ_iff.2 (Sum.Lex.inr_lt_inr_iff.1 hab))
    (Fin.cases ⟨toLex (.inl ()), rfl⟩ fun i => ⟨toLex (.inr i), rfl⟩)

/-- **Example III** (eqs. (40)–(41)): for every `n` there is a domain `D_n` whose spectrum is the
chain `α_n < … < α_0` of length `n + 1`. `D_{n+1} = Frac(D_n)[[y]] ×_{Frac(D_n)} D_n` is the
construction of Example II, eq. (38). -/
theorem chain (n : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R), Nonempty (PrimeSpectrum R ≃o Fin (n + 1)) := by
  induction n with
  | zero =>
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact ⟨ℚ, inferInstance, inferInstance, ⟨⟨Equiv.ofUnique _ _,
      fun {a b} => ⟨fun _ => (Subsingleton.elim a b) ▸ le_rfl, fun _ => le_rfl⟩⟩⟩⟩
  | succ n ih =>
    obtain ⟨D, _, _, ⟨e⟩⟩ := ih
    let F := FractionRing D
    have hι : Function.Injective (algebraMap D F) := IsFractionRing.injective D F
    exact ⟨pb (constantCoeff : F⟦X⟧ →+* F) (algebraMap D F), inferInstance,
      Function.Injective.isDomain (p₁ _ _) (p₁_inj hι),
      ⟨(dm (ps_surj F) (ps_loc F) hι).trans ((OrderIso.sumLexCongr (punctUnit F) e).trans
        (unitLexFin n))⟩⟩

/-- Every finite chain (the simplest DNNs) is a prime spectrum. -/
theorem realizable_chain (n : ℕ) : Spectrum.Realizable (Fin (n + 1)) := by
  obtain ⟨R, _, _, h⟩ := chain n
  exact ⟨R, inferInstance, h⟩

/-- **Joining maximal points**: `Spec(ℚ[[x]] ×_ℚ ℚ[[y]])` is the confluence `{β₁, β₂ < α}`: two
generic points (in a DNN, outputs or tips) below one closed point (an input or a tank). This poset
is not a chain. -/
noncomputable def confluence :
    PrimeSpectrum (pb (constantCoeff : ℚ⟦X⟧ →+* ℚ) (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ≃o
      WithTop (Unit ⊕ Unit) :=
  (wedge (ps_surj ℚ) (ps_surj ℚ) (ps_loc ℚ) (ps_loc ℚ)).trans
    (OrderIso.withTopCongr (OrderIso.sumCongr (punctUnit ℚ) (punctUnit ℚ)))

theorem realizable_confluence : Spectrum.Realizable (WithTop (Unit ⊕ Unit)) :=
  ⟨_, inferInstance, ⟨confluence⟩⟩

end Examples

end Lewis
