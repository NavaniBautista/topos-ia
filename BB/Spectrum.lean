/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import Mathlib

/-!
# Belfiore–Bennequin, Appendix B (Prop B.1): the space of a DNN as a prime spectrum

Prop B.1 says that the canonical (sober) space of a DNN is the Zariski spectrum of a commutative
ring (Hochster; for finite posets, Lewis 1973). This file has **Example I** of the paper and the
disjoint unions:

* `shadoks` (p. 126): for any discrete valuation ring `R`, `Spec R` is the poset of Shadoks
  `{β < α}`. It has exactly two points, the generic point `⊥` and the closed point `𝔪`, and
  `⊥ ⤳ 𝔪` in the Zariski topology.
* `shadoks_powerSeries`: in particular `Spec k[[x]]`, the paper's example.
* `specProd`, `Realizable.sum`: `Spec(R × S) ≃o Spec R ⊕ Spec S`. Realizable posets contain the
  point (`realizable_unit`) and the Shadoks (`realizable_shadoks`), and are closed under disjoint
  unions.

The two gluings of the paper, the chains of Examples II–III and the trees are in `BB/Lewis.lean` and
`BB/LewisTree.lean`. Every finite poset is a prime spectrum: `Lewis.realizable_finite`, in
`BB/LewisFinite.lean`.
-/

open IsLocalRing

namespace Spectrum

/-- **Prop B.1, Example I**: the spectrum of a DVR is the two-point poset of Shadoks: a generic
point specializing to a closed point, and nothing else. -/
theorem shadoks (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ∃ p q : PrimeSpectrum R, p < q ∧ p ⤳ q ∧ ∀ x : PrimeSpectrum R, x = p ∨ x = q := by
  let p : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum R := ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩
  have hq : maximalIdeal R ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  have hpq : p < q := lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal p q).1 bot_le)
    fun h => hq (congrArg PrimeSpectrum.asIdeal h).symm
  refine ⟨p, q, hpq, (PrimeSpectrum.le_iff_specializes p q).1 hpq.le, fun x => ?_⟩
  by_cases hx : x.asIdeal = ⊥
  · exact .inl (PrimeSpectrum.ext hx)
  · obtain ⟨P, -, hP⟩ := ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).1 ‹_›).2
    have h1 := hP x.asIdeal ⟨hx, x.isPrime⟩
    have h2 := hP (maximalIdeal R) ⟨hq, (maximalIdeal.isMaximal R).isPrime⟩
    exact .inr (PrimeSpectrum.ext (h1.trans h2.symm))

/-- The paper's example: `Spec k[[x]]` is the poset of Shadoks. -/
theorem shadoks_powerSeries (k : Type*) [Field k] :
    ∃ p q : PrimeSpectrum (PowerSeries k), p < q ∧ p ⤳ q ∧ ∀ x, x = p ∨ x = q :=
  shadoks _

/-- **Prop B.1, closure under disjoint unions**: `Spec(R × S)` is the disjoint union (as a poset) of
`Spec R` and `Spec S`. So the posets realized as prime spectra (Example I and points) are closed
under finite disjoint unions, e.g. forests of Shadoks and isolated layers. -/
noncomputable def specProd (R S : Type*) [CommRing R] [CommRing S] :
    PrimeSpectrum (R × S) ≃o PrimeSpectrum R ⊕ PrimeSpectrum S :=
  OrderIso.symm
    { toEquiv := (PrimeSpectrum.primeSpectrumProd R S).symm
      map_rel_iff' := by
        rintro (a | a) (b | b) <;>
          simp only [← PrimeSpectrum.asIdeal_le_asIdeal,
            PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal,
            PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal, Sum.inl_le_inl_iff,
            Sum.inr_le_inr_iff, Sum.not_inl_le_inr, Sum.not_inr_le_inl, iff_false]
        · refine ⟨fun h x hx => ?_, fun h p hp => (Ideal.mem_prod _ _).2
            ⟨h ((Ideal.mem_prod _ _).1 hp).1, Submodule.mem_top⟩⟩
          exact ((Ideal.mem_prod _ _).1 (h (x := (x, 0))
            ((Ideal.mem_prod _ _).2 ⟨hx, Submodule.mem_top⟩))).1
        · intro h
          exact b.isPrime.ne_top
              ((Ideal.eq_top_iff_one _).2 ((Ideal.mem_prod _ _).1 (h (x := (0, 1))
            ((Ideal.mem_prod _ _).2 ⟨a.asIdeal.zero_mem, Submodule.mem_top⟩))).2)
        · intro h
          exact b.isPrime.ne_top
              ((Ideal.eq_top_iff_one _).2 ((Ideal.mem_prod _ _).1 (h (x := (1, 0))
            ((Ideal.mem_prod _ _).2 ⟨Submodule.mem_top, a.asIdeal.zero_mem⟩))).1)
        · refine ⟨fun h x hx => ?_, fun h p hp => (Ideal.mem_prod _ _).2
            ⟨Submodule.mem_top, h ((Ideal.mem_prod _ _).1 hp).2⟩⟩
          exact ((Ideal.mem_prod _ _).1 (h (x := (0, x))
            ((Ideal.mem_prod _ _).2 ⟨Submodule.mem_top, hx⟩))).2 }

/-! ## Realizable posets -/

/-- A poset is *realizable* (Prop B.1) if it is the prime spectrum of a commutative ring. -/
def Realizable (P : Type) [PartialOrder P] : Prop :=
  ∃ (R : Type) (_ : CommRing R), Nonempty (PrimeSpectrum R ≃o P)

/-- A single layer (a point) is realizable, by any field. -/
theorem realizable_unit : Realizable Unit :=
  ⟨ℚ, inferInstance, ⟨⟨Equiv.ofUnique _ _,
    fun {a b} => ⟨fun _ => (Subsingleton.elim a b) ▸ le_rfl, fun _ => le_rfl⟩⟩⟩⟩

/-- The Shadoks `0 < 1` are realizable, by `ℚ[[x]]` (Example I). -/
theorem realizable_shadoks : Realizable (Fin 2) := by
  obtain ⟨p, q, hpq, -, hall⟩ := shadoks_powerSeries ℚ
  classical
  refine ⟨PowerSeries ℚ, inferInstance, ⟨{
    toFun := fun x => if x = p then 0 else 1
    invFun := fun i => if i = 0 then p else q
    left_inv := fun x => by rcases hall x with rfl | rfl <;> simp [hpq.ne']
    right_inv := fun i => by fin_cases i <;> simp [hpq.ne']
    map_rel_iff' := ?_ }⟩⟩
  intro a b
  have hqp : ¬ q ≤ p := fun h => lt_irrefl _ (hpq.trans_le h)
  rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
    simp only [Equiv.coe_fn_mk, if_neg hpq.ne', le_refl, iff_true, hpq.le]
  · exact by decide
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h hqp⟩

/-- **Prop B.1, closure**: realizable posets are closed under disjoint union (product of rings). -/
theorem Realizable.sum {P Q : Type} [PartialOrder P] [PartialOrder Q] (hP : Realizable P)
    (hQ : Realizable Q) : Realizable (P ⊕ Q) := by
  obtain ⟨R, _, ⟨e⟩⟩ := hP
  obtain ⟨S, _, ⟨f⟩⟩ := hQ
  exact ⟨R × S, inferInstance, ⟨(specProd R S).trans (OrderIso.sumCongr e f)⟩⟩

/-- Example: a network with one Shadoks pair and one isolated layer is the spectrum of a ring. -/
example : Realizable (Fin 2 ⊕ Unit) := realizable_shadoks.sum realizable_unit

end Spectrum
