/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import BB.Lewis

/-!
# Prop B.1: gluing spectra by a fibre product over a product of fields (Fontana–Lewis)

BB p. 126: the space of a DNN "is the Zariski spectrum of a commutative ring which is the fiber
product of a finite set of local rings over a product of fields". This is the general gluing step.
Its data:
- `f : A ↠ k^r` surjective: it picks `r` closed points `𝔪ⱼ = ker (evⱼ ∘ f)` of `Spec A`, each with
  residue field `k`;
- `g : B → k^r` arbitrary: it picks `r` points `𝔫ⱼ = ker (evⱼ ∘ g)` of `Spec B`.

**`glue`**: `Spec(A ×_{k^r} B) ≃o Glue`. Its underlying set is `(Spec A ∖ {𝔪ⱼ}) ⊔ Spec B`; the
orders of the two pieces are kept, and a prime `Q` of `A` lies below a prime `q` of `B` iff, for
some `j`, `Q ⊆ 𝔪ⱼ` and `𝔫ⱼ ⊆ q`. The closed points `𝔪ⱼ` are replaced by the points `𝔫ⱼ`: this is the
pushout of `Spec A ← {r points} → Spec B`. Gluing along several points at once is what lets one
layer lie below two maximal layers, as in a residual block.

`Lewis.dm` (`r = 1`, `g` injective) and `Lewis.wedge` (`r = 1`, `g` surjective) are special cases.
-/

open IsLocalRing

namespace Lewis

section Glue

variable {A B k : Type} [CommRing A] [CommRing B] [Field k] {r : ℕ}
  (f : A →+* (Fin r → k)) (g : B →+* (Fin r → k))

/-- The glued closed points `𝔪ⱼ` of `Spec A`. -/
def mA (j : Fin r) : Ideal A := RingHom.ker ((Pi.evalRingHom (fun _ => k) j).comp f)

/-- The points `𝔫ⱼ` of `Spec B` they are glued to. -/
def nB (j : Fin r) : Ideal B := RingHom.ker ((Pi.evalRingHom (fun _ => k) j).comp g)

/-- The primes of `A` other than the glued closed points. -/
abbrev UA := {Q : PrimeSpectrum A // ∀ j, Q.asIdeal ≠ mA f j}

/-- The glued poset `(Spec A ∖ {𝔪ⱼ}) ⊔ Spec B`. -/
def Glue {A B k : Type} [CommRing A] [CommRing B] [Field k] {r : ℕ} (f : A →+* (Fin r → k))
    (_g : B →+* (Fin r → k)) : Type :=
  UA f ⊕ PrimeSpectrum B

variable {f g}

/-- The order of the glued poset. -/
def Glue.le : Glue f g → Glue f g → Prop
  | .inl Q, .inl Q' => Q ≤ Q'
  | .inr q, .inr q' => q ≤ q'
  | .inl Q, .inr q => ∃ j, Q.1.asIdeal ≤ mA f j ∧ nB g j ≤ q.asIdeal
  | .inr _, .inl _ => False

instance : PartialOrder (Glue f g) where
  le := Glue.le
  le_refl a := by cases a <;> exact le_rfl
  le_trans := by
    rintro (Q₁ | q₁) (Q₂ | q₂) (Q₃ | q₃) h₁ h₂
    · exact le_trans (α := UA f) h₁ h₂
    · obtain ⟨j, a, b⟩ := (h₂ : ∃ j, Q₂.1.asIdeal ≤ mA f j ∧ nB g j ≤ q₃.asIdeal)
      exact ⟨j, (show Q₁.1.asIdeal ≤ Q₂.1.asIdeal from h₁).trans a, b⟩
    · exact (h₂ : False).elim
    · obtain ⟨j, a, b⟩ := (h₁ : ∃ j, Q₁.1.asIdeal ≤ mA f j ∧ nB g j ≤ q₂.asIdeal)
      exact ⟨j, a, b.trans (show q₂.asIdeal ≤ q₃.asIdeal from h₂)⟩
    · exact (h₁ : False).elim
    · exact (h₁ : False).elim
    · exact (h₂ : False).elim
    · exact le_trans (α := PrimeSpectrum B) h₁ h₂
  le_antisymm a b := by
    rcases a with Q₁ | q₁ <;> rcases b with Q₂ | q₂ <;> simp only [Glue.le]
    · exact fun h₁ h₂ => congrArg Sum.inl (le_antisymm h₁ h₂)
    · exact fun _ h => h.elim
    · exact fun h => h.elim
    · exact fun h₁ h₂ => congrArg Sum.inr (le_antisymm h₁ h₂)

variable (hf : Function.Surjective f)

include hf in
lemma evf_surj (j : Fin r) : Function.Surjective ((Pi.evalRingHom (fun _ => k) j).comp f) :=
  (Function.surjective_eval j).comp hf

include hf in
lemma mA_max (j : Fin r) :
    (mA f j).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (evf_surj hf j)

lemma mem_kerf {s : A} : s ∈ RingHom.ker f ↔ ∀ j, s ∈ mA f j := by
  simp only [RingHom.mem_ker, mA, RingHom.comp_apply, Pi.evalRingHom_apply]
  exact funext_iff

include hf in
/-- A prime other than the `𝔪ⱼ` misses some `s ∈ ker f = ⋂ 𝔪ⱼ`. -/
lemma exists_kerf_not_mem (Q : UA f) : ∃ s ∈ RingHom.ker f, s ∉ Q.1.asIdeal := by
  classical
  have : ∀ j, ∃ s ∈ mA f j, s ∉ Q.1.asIdeal := fun j => by
    by_contra h
    exact Q.2 j ((mA_max hf j).eq_of_le Q.1.isPrime.ne_top fun s hs => by_contra fun h' =>
      h ⟨s, hs, h'⟩).symm
  choose s hs hsQ using this
  refine ⟨∏ j, s j, mem_kerf.2 fun j => ?_, fun h => ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact Ideal.mul_mem_right _ _ (hs j)
  · have := Q.1.isPrime
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hsQ j hj

/-- `(s v, 0) ∈ A ×_{k^r} B` for `s ∈ ker f`. -/
def liftG {s : A} (hs : s ∈ RingHom.ker f) (v : A) : pb f g :=
  ⟨(s * v, 0), by
    change f (s * v) = g 0
    rw [map_mul, RingHom.mem_ker.1 hs, zero_mul, map_zero]⟩

lemma liftG_mul {s : A} (hs : s ∈ RingHom.ker f) (v w : A) :
    liftG (g := g) hs v * liftG hs w = liftG hs 1 * liftG hs (v * w) :=
  Subtype.ext
      (Prod.ext (by simp only [liftG, Subring.coe_mul, Prod.fst_mul]; ring) (by simp [liftG]))

lemma liftG_one_mul {s : A} (hs : s ∈ RingHom.ker f) (x : pb f g) :
    liftG hs 1 * x = liftG hs x.1.1 :=
  Subtype.ext (Prod.ext (by simp [liftG]) (by simp [liftG]))

/-- The map `Glue → Spec (A ×_{k^r} B)`. -/
def ψG : Glue f g → PrimeSpectrum (pb f g)
  | .inl Q => PrimeSpectrum.comap (p₁ f g) Q.1
  | .inr q => PrimeSpectrum.comap (p₂ f g) q

include hf in
lemma ψG_le (a b : Glue f g) : ψG a ≤ ψG b ↔ a ≤ b := by
  classical
  rcases a with Q₁ | q₁ <;> rcases b with Q₂ | q₂
  · -- two primes of `A`
    change _ ↔ Q₁ ≤ Q₂
    refine ⟨fun h v hv => ?_, fun h => comap_mono' _ h⟩
    obtain ⟨s, hs, hsQ⟩ := exists_kerf_not_mem hf Q₂
    have h' : liftG (g := g) hs v ∈ (ψG (f := f) (g := g) (.inl Q₂)).asIdeal :=
      h (show s * v ∈ Q₁.1.asIdeal from Q₁.1.asIdeal.mul_mem_left s hv)
    exact (Q₂.1.isPrime.mem_or_mem (show s * v ∈ Q₂.1.asIdeal from h')).resolve_left hsQ
  · -- a prime of `A` below a prime of `B`
    change _ ↔ ∃ j, Q₁.1.asIdeal ≤ mA f j ∧ nB g j ≤ q₂.asIdeal
    constructor
    · intro h
      by_contra hne
      push Not at hne
      -- `J = {j | Q₁ ⊆ 𝔪ⱼ}`; for `j ∈ J` pick `bⱼ ∈ 𝔫ⱼ ∖ q₂`
      have hb : ∀ j, Q₁.1.asIdeal ≤ mA f j → ∃ b ∈ nB g j, b ∉ q₂.asIdeal := fun j hj =>
        Set.not_subset.1 (hne j hj)
      have hq : ∀ j, ¬ Q₁.1.asIdeal ≤ mA f j → ∃ a ∈ Q₁.1.asIdeal, a ∉ mA f j := fun j hj =>
        Set.not_subset.1 hj
      let J := Finset.univ.filter fun j => Q₁.1.asIdeal ≤ mA f j
      choose! b hbn hbq using hb
      choose! a ha ham using hq
      let β : B := ∏ j ∈ J, b j
      have hβ : β ∉ q₂.asIdeal := fun h => by
        have := q₂.isPrime
        obtain ⟨j, hj, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h
        exact hbq j (Finset.mem_filter.1 hj).2 h
      -- `α ∈ Q₁` with `f α = g β`
      have hinv : ∀ j, j ∉ J → ∃ y : A, f y = Pi.single j ((f (a j) j)⁻¹) := fun j _ => hf _
      choose! y hy using hinv
      obtain ⟨x, hx⟩ := hf (g β)
      let α : A := (∑ j ∈ Finset.univ.filter (· ∉ J), a j * y j) * x
      have hαQ : α ∈ Q₁.1.asIdeal := Q₁.1.asIdeal.mul_mem_right _
        (Ideal.sum_mem _ fun j hj => Q₁.1.asIdeal.mul_mem_right _
          (ha j (by simpa [J] using (Finset.mem_filter.1 hj).2)))
      have hfα : f α = g β := by
        funext i
        simp only [α, map_mul, map_sum, Pi.mul_apply, Finset.sum_apply, ← hx]
        by_cases hi : i ∈ J
        · have h0 : g β i = 0 := by
            have : β ∈ nB g i := by
              simp only [β]
              rw [← Finset.mul_prod_erase _ _ hi]
              exact Ideal.mul_mem_right _ _ (hbn i (Finset.mem_filter.1 hi).2)
            simpa [nB] using this
          rw [← hx] at h0
          rw [h0, mul_zero]
        · rw [Finset.sum_eq_single_of_mem i (by simpa using hi)]
          · rw [hy i hi, Pi.single_eq_same]
            have hnot : ¬ Q₁.1.asIdeal ≤ mA f i := by simpa [J] using hi
            have hai : f (a i) i ≠ 0 := fun h0 => ham i hnot (show a i ∈ mA f i from h0)
            rw [mul_inv_cancel₀ hai, one_mul]
          · intro j hj hji
            rw [hy j (Finset.mem_filter.1 hj).2, Pi.single_eq_of_ne hji.symm, mul_zero]
      exact hβ (h (x := ⟨(α, β), hfα⟩) hαQ)
    · rintro ⟨j, hQ, hn⟩ x hx
      change x.1.2 ∈ q₂.asIdeal
      apply hn
      change (g x.1.2) j = 0
      rw [← pb_eq f g x]
      exact hQ hx
  · -- a prime of `B` is never below a prime of `A`
    refine iff_of_false (fun h => ?_) (fun h => h)
    obtain ⟨s, hs, hsQ⟩ := exists_kerf_not_mem hf Q₂
    have h' : liftG (g := g) hs 1 ∈ (ψG (f := f) (g := g) (.inl Q₂)).asIdeal :=
      h (show (0 : B) ∈ q₁.asIdeal from q₁.asIdeal.zero_mem)
    exact hsQ (by simpa using (show s * 1 ∈ Q₂.1.asIdeal from h'))
  · exact comap_surj_le (p₂_surj f g hf) q₁ q₂

omit hf in
lemma ψG_surj (hf : Function.Surjective f) : Function.Surjective (ψG (f := f) (g := g)) := by
  intro P
  by_cases h : RingHom.ker (p₂ f g) ≤ P.asIdeal
  · obtain ⟨q, rfl⟩ := comap_of_ker_le (p₂_surj f g hf) P h
    exact ⟨.inr q, rfl⟩
  obtain ⟨x, hx, hxP⟩ := Set.not_subset.1 h
  have hx2 : x.1.2 = 0 := RingHom.mem_ker.1 hx
  have hs : x.1.1 ∈ RingHom.ker f := RingHom.mem_ker.2 ((pb_eq f g x).trans (by rw [hx2, map_zero]))
  set s := x.1.1
  have hx' : x = liftG (g := g) hs 1 := Subtype.ext (Prod.ext (mul_one s).symm hx2)
  have := P.isPrime
  let Q : Ideal A :=
    { carrier := {v | liftG (g := g) hs v ∈ P.asIdeal}
      add_mem' := fun {v w} hv hw => by
        have e : liftG (g := g) hs (v + w) = liftG hs v + liftG hs w :=
          Subtype.ext (Prod.ext (mul_add _ _ _) (add_zero 0).symm)
        change liftG hs (v + w) ∈ P.asIdeal
        rw [e]; exact P.asIdeal.add_mem hv hw
      zero_mem' := by
        have e : liftG (g := g) hs 0 = 0 := Subtype.ext (Prod.ext (mul_zero _) rfl)
        change liftG hs 0 ∈ P.asIdeal
        rw [e]; exact P.asIdeal.zero_mem
      smul_mem' := fun a v hv => by
        have e := liftG_mul (g := g) hs a v
        have : liftG (g := g) hs 1 * liftG hs (a * v) ∈ P.asIdeal := e ▸ P.asIdeal.mul_mem_left _ hv
        exact (P.isPrime.mem_or_mem this).resolve_left (hx' ▸ hxP) }
  have hQ : Q.IsPrime := by
    refine ⟨fun htop => hxP ?_, fun {v w} hvw => ?_⟩
    · have : (1 : A) ∈ Q := htop ▸ Submodule.mem_top
      exact hx' ▸ this
    · have : liftG (g := g) hs v * liftG hs w ∈ P.asIdeal := by
        rw [liftG_mul]; exact P.asIdeal.mul_mem_left _ hvw
      exact P.isPrime.mem_or_mem this
  have hsQ : s ∉ Q := fun hsQ => hxP <| by
    have e : liftG (g := g) hs s = liftG hs 1 * liftG hs 1 :=
      Subtype.ext (Prod.ext (by simp [liftG]) (by simp [liftG]))
    have : liftG (g := g) hs 1 * liftG hs 1 ∈ P.asIdeal := e ▸ hsQ
    exact hx' ▸ (P.isPrime.mem_or_mem this).elim id id
  refine ⟨.inl ⟨⟨Q, hQ⟩, fun j he => hsQ ?_⟩, PrimeSpectrum.ext ?_⟩
  · rw [show Q = mA f j from he]; exact mem_kerf.1 hs j
  · ext y
    change liftG (g := g) hs y.1.1 ∈ P.asIdeal ↔ y ∈ P.asIdeal
    rw [← liftG_one_mul hs y, ← hx']
    exact ⟨fun h => (P.isPrime.mem_or_mem h).resolve_left hxP, fun h => P.asIdeal.mul_mem_left _ h⟩

/-- **Gluing over a product of fields** (BB Prop B.1, Fontana–Lewis): for `f : A ↠ k^r` and any
`g : B → k^r`, `Spec(A ×_{k^r} B)` is `Spec A` and `Spec B` glued by replacing the closed points
`𝔪ⱼ` of `Spec A` with the points `𝔫ⱼ` of `Spec B`. -/
noncomputable def glue : PrimeSpectrum (pb f g) ≃o Glue f g :=
  (isoOf _ (ψG_le hf) (ψG_surj hf)).symm

end Glue

end Lewis
